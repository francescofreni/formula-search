import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape32

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((((({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))) ∧ (({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T, A} in G) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({A} ⊥ {Y} | {T, B} in G)))) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar T,A]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [2] [1] [0, 3]))))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[0, 2], []⟩ [2] [1] [0])))))
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

-- The four roles are T, Y, A, B in that order. A pattern asks for some directed
-- paths (d) and k common sources (b). Each common source supplies one fair bit.
-- The binary table assigns probability 1/(2+m) to true for m true inputs.
-- When cut is true, wt drops the T factor. Restricting to T = true in clash
-- then gives the interventional marginal at Y = true.
abbrev R := Fin 4
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev E := R × R

structure Pattern (k : ℕ) where
  d : List E
  b : Fin k → E

variable {k n : ℕ}

def countD (d : List E) (v : R) (x : Bits 4) : ℕ :=
  (d.map fun e => if e.2 = v ∧ x e.1 = true then 1 else 0).sum

def countH (b : Fin k → E) (v : R) (z : Bits k) : ℕ :=
  ∑ i, if ((b i).1 = v ∨ (b i).2 = v) ∧ z i = true then 1 else 0

def prob (m : ℕ) (v : Bool) : ℚ :=
  if v then 1 / (2 + (m : ℚ)) else (1 + (m : ℚ)) / (2 + (m : ℚ))

def ker (P : Pattern k) (v : R) (x : Bits 4) (z : Bits k) : ℚ :=
  prob (countD P.d v x + countH P.b v z) (x v)

def wt (P : Pattern k) (cut : Bool) (x : Bits 4) (z : Bits k) : ℚ :=
  (∏ _i : Fin k, (1/2 : ℚ)) *
  ∏ v : R, if cut = true ∧ v = 0 then 1 else ker P v x z

def law (P : Pattern k) (cut : Bool) (x : Bits 4) : ℚ :=
  ∑ z, wt P cut x z

def clash (P : Pattern k) : Prop :=
  F.eval (law P false) (fun _ => true) ≠
    marg (law P true) {0,1} (fun _ => true)

instance (P : Pattern k) : Decidable (clash P) := by unfold clash; infer_instance

section
variable {G : Graph (Fin n)} {r : R → Fin n}
-- Hidden here means outside the four bound roles. Line uses at least one
-- edge and requires every internal vertex to be hidden. D and H state the
-- existence of a directed path and of two paths from a common hidden source.
def Hidden (r : R → Fin n) (i : Fin n) : Prop := ∀ a, i ≠ r a

inductive Line (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop where
| edge {j} : i ∈ G j → Line G r i j
| step {j l} : Line G r i j → Hidden r j → j ∈ G l → Line G r i l

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Line G r (r a) (r b)
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Line G r i (r a) ∧ Line G r i (r b)

theorem Hsym {a b : R} (h : H G r a b) : H G r b a :=
  let ⟨i,hi,ha,hb⟩ := h
  ⟨i,hi,hb,ha⟩

theorem prependLine {i j l : Fin n} (e : i ∈ G j) (hj : Hidden r j)
    (p : Line G r j l) : Line G r i l := by
  induction p with
  | edge h => exact .step (.edge e) hj h
  | step _ h t ih => exact .step ih h t

theorem inRole {a : R} {l : List R} (h : a ∈ l) : r a ∈ roleSet r l :=
  List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,h,rfl⟩)

-- A color assigned to a child passes to each unconditioned parent. Every
-- ancestor gets a color, including each conditioned vertex. Thus two parents
-- joined by moralization have the same color if neither is conditioned.
theorem cutDir {ι : Type} [Fintype ι] [DecidableEq ι] {J : Graph ι} {X Y Z : Finset ι} (tag : ι → Fin 3 → Prop)
    (uniq : ∀ i a b, tag i a → tag i b → a = b)
    (prop : ∀ i j c, j ∈ J i → tag i c → ∃ d, tag j d ∧ (j ∉ Z → d = c))
    (live : ∀ i ∈ Z, ∃ c, tag i c)
    (cx cy : Fin 3) (ne : cx ≠ cy)
    (sx : ∀ i ∈ X, tag i cx) (sy : ∀ i ∈ Y, tag i cy) : DSepDir J X Y Z := by
  let A := ancestors J (X ∪ Y ∪ Z)
  have allA : ∀ i ∈ A, ∃ c, tag i c := by
    unfold A ancestors
    generalize Fintype.card ι = m
    induction m with
    | zero =>
      intro i hi
      simp only [Function.iterate_zero_apply, mem_union] at hi
      rcases hi with (hx|hy)|hz
      · exact ⟨_,sx i hx⟩
      · exact ⟨_,sy i hy⟩
      · exact live i hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact ih i hi
      obtain ⟨j,hj,e⟩ := (mem_filter.mp hi).2
      obtain ⟨c,t⟩ := ih j hj
      obtain ⟨d,h,_⟩ := prop j i c e t
      exact ⟨d,h⟩
  have keep : ∀ m i, i ∈ (addNeighbours J A Z)^[m] (X \ Z) → i ∉ Z ∧ tag i cx := by
    intro m
    induction m with
    | zero =>
      intro i hi
      exact ⟨(mem_sdiff.mp hi).2,sx i (mem_sdiff.mp hi).1⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact ih i hi
      obtain ⟨ni,j,hj,_,hia,hadj⟩ := (mem_filter.mp hi).2
      obtain ⟨nj,tj⟩ := ih j hj
      refine ⟨ni,?_⟩
      rcases hadj with e|e|⟨l,hl,ej,ei⟩
      · obtain ⟨d,h,eq⟩ := prop j i cx e tj
        rwa [← eq ni]
      · obtain ⟨c,h⟩ := allA i hia
        obtain ⟨d,g,eq⟩ := prop i j c e h
        rwa [← uniq _ _ _ g tj,eq nj]
      · obtain ⟨c,h⟩ := allA l hl
        obtain ⟨d,g,eq⟩ := prop l j c ej h
        obtain ⟨u,f,eu⟩ := prop l i c ei h
        rwa [← uniq _ _ _ g tj,eq nj,← eu ni]
  exact disjoint_left.mpr fun {i} hi hy =>
    ne (uniq i _ _ (keep _ i hi).2 (sy i (mem_sdiff.mp hy).1))

-- Extend a coloring of the roles to a hidden vertex by looking downstream
-- to the first colored role along any path that enters it without a cut.
-- The fork condition makes the color unique. The directed condition lets
-- us propagate the color through a parent that is itself a role.
def Tag (G : Graph (Fin n)) (r : R → Fin n) (m : Mut 4) (c : R → Fin 3)
    (i : Fin n) (d : Fin 3) : Prop :=
  ∃ a, c a = d ∧ d ≠ 0 ∧
    (i = r a ∨ (Hidden r i ∧ a ∉ m.bar ∧ Line G r i (r a)))

theorem cut (G : Graph (Fin n)) (r : R → Fin n) (hr : Function.Injective r)
    (m : Mut 4) (X Y Z : List R) (c : R → Fin 3)
    (sx : ∀ a ∈ X, c a = 1) (sy : ∀ a ∈ Y, c a = 2) (sz : ∀ a ∈ Z, c a ≠ 0)
    (dir : ∀ a b, b ∉ m.bar → a ∉ m.under → a ∉ Z → c b ≠ 0 → D G r a b → c a = c b)
    (fork : ∀ a b, a ∉ m.bar → b ∉ m.bar → c a ≠ 0 → c b ≠ 0 → H G r a b → c a = c b) :
    DSep (m.graph G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  have uniq : ∀ i a b, Tag G r m c i a → Tag G r m c i b → a = b := by
    rintro i _ _ ⟨a,rfl,na,ha⟩ ⟨b,rfl,nb,hb⟩
    rcases ha with rfl|⟨h,u,l⟩ <;> rcases hb with e|⟨h',v,l'⟩
    · rw [hr e]
    · exact (h' a rfl).elim
    · exact (h b e).elim
    · exact fork a b u v na nb ⟨i,h,l,l'⟩
  have prop : ∀ i j d, j ∈ m.graph G r i → Tag G r m c i d →
      ∃ e, Tag G r m c j e ∧ (j ∉ roleSet r Z → e = d) := by
    rintro i j _ h ⟨b,rfl,nb,t⟩
    obtain ⟨e,nu⟩ := mem_sdiff.mp h
    have ni : i ∉ roleSet r m.bar := by
      intro hi
      simp [bar,hi] at e
    rw [bar, ite_eq_right ni] at e
    have p : b ∉ m.bar ∧ Line G r j (r b) := by
      rcases t with rfl|⟨hi,v,l⟩
      · exact ⟨fun f => ni (inRole f),.edge e⟩
      · exact ⟨v,prependLine e hi l⟩
    by_cases hj : Hidden r j
    · exact ⟨_,⟨b,rfl,nb,.inr ⟨hj,p⟩⟩,fun _ => rfl⟩
    unfold Hidden at hj
    push Not at hj
    obtain ⟨a,rfl⟩ := hj
    have eq : a ∉ Z → c a = c b :=
      fun f => dir a b p.1 (fun g => nu (inRole g)) f nb p.2
    have na : c a ≠ 0 := by
      by_cases z : a ∈ Z
      · exact sz a z
      · rwa [eq z]
    exact ⟨_,⟨a,rfl,na,.inl rfl⟩,fun f => eq (fun g => f (inRole g))⟩
  have live : ∀ i ∈ roleSet r Z, ∃ d, Tag G r m c i d := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ⟨_,a,rfl,sz a ha,.inl rfl⟩
  have x : ∀ i ∈ roleSet r X, Tag G r m c i 1 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ⟨a,sx a ha,by decide,.inl rfl⟩
  have y : ∀ i ∈ roleSet r Y, Tag G r m c i 2 := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ⟨a,sy a ha,by decide,.inl rfl⟩
  exact ⟨cutDir _ uniq prop live 1 2 (by decide) x y,
    cutDir _ uniq prop live 2 1 (by decide) y x⟩
end

noncomputable section
open Classical

-- Realize a pattern inside the given DAG. There is no disjointness condition
-- on the paths, and s may assign several independent bits to the same vertex.
-- A hidden vertex has a coordinate for each role bit and each source bit.
structure Net (n k : ℕ) where
  G : Graph (Fin n)
  r : R → Fin n
  inj : Function.Injective r
  P : Pattern k
  s : Fin k → Fin n
  hs : ∀ j, Hidden r (s j)
  hd : ∀ e ∈ P.d, D G r e.1 e.2
  hb : ∀ j, Line G r (s j) (r (P.b j).1) ∧ Line G r (s j) (r (P.b j).2)

abbrev Wire (k : ℕ) := R ⊕ Fin k

def signal (p : Bits 4) (z : Bits k) : Wire k → Bool := Sum.elim p z

namespace Net
variable (M : Net n k)

def src : Wire k → Fin n := Sum.elim M.r M.s

def size (i : Fin n) : ℕ :=
  if Hidden M.r i then Fintype.card (Wire k → Bool) else Fintype.card Bool

abbrev V (i : Fin n) := Fin (M.size i)
abbrev State := ∀ i, M.V i

def memory {i : Fin n} (h : Hidden M.r i) : M.V i ≃ (Wire k → Bool) :=
  (finCongr (show M.size i = _ from ite_eq_left h)).trans (Fintype.equivFin _).symm

def bit {i : Fin n} (h : ¬Hidden M.r i) : M.V i ≃ Bool :=
  (finCongr (show M.size i = _ from ite_eq_right h)).trans (Fintype.equivFin _).symm

theorem vis (a : R) : ¬ Hidden M.r (M.r a) := fun h => h a rfl

def index {i : Fin n} (h : ¬ Hidden M.r i) : R :=
  Classical.choose (show ∃ a, i = M.r a from _root_.not_forall_not.mp h)

theorem index_eq {i : Fin n} (h : ¬ Hidden M.r i) : i = M.r (M.index h) :=
  Classical.choose_spec (show ∃ a, i = M.r a from _root_.not_forall_not.mp h)

theorem index_r (a : R) : M.index (M.vis a) = a := M.inj (M.index_eq (M.vis a)).symm

def obs (x : M.State) (a : R) : Bool := M.bit (M.vis a) (x (M.r a))
def seeds (x : M.State) (j : Fin k) : Bool := M.memory (M.hs j) (x (M.s j)) (.inr j)

-- The canonical state for role assignment p and source assignment z stores
-- each signal wherever it can travel without passing through a role.
def build (p : Bits 4) (z : Bits k) : M.State := fun i =>
  if h : Hidden M.r i then
    (M.memory h).symm (fun w =>
      if M.src w = i ∨ Line M.G M.r (M.src w) i then signal p z w else false)
  else (M.bit h).symm (p (M.index h))

@[simp] theorem obs_build (p : Bits 4) (z : Bits k) : M.obs (M.build p z) = p := by
  funext a
  simp [obs,build,M.vis,M.index_r]

@[simp] theorem seeds_build (p : Bits 4) (z : Bits k) : M.seeds (M.build p z) = z := by
  funext j
  simp [seeds,build,M.hs,src,signal]

def read (i : Fin n) (w : Wire k) (v : M.V i) : Bool :=
  if h : Hidden M.r i then M.memory h v w else M.bit h v

theorem relay {w : Wire k} {i : Fin n} (l : Line M.G M.r (M.src w) i) :
    ∃ j ∈ M.G i, M.src w = j ∨ Hidden M.r j ∧ Line M.G M.r (M.src w) j := by
  cases l with
  | edge h => exact ⟨_,h,.inl rfl⟩
  | step t h e => exact ⟨_,e,.inr ⟨h,t⟩⟩

-- Read from the last parent on one witnessing path. Only the graph and the
-- requested signal determine which parent to use.
def tap (i : Fin n) (x : M.State) (w : Wire k) : Bool :=
  if h : Line M.G M.r (M.src w) i then
    let j := (M.relay h).choose
    M.read j w (x j)
  else false

theorem tap_local {i : Fin n} {x y : M.State} (h : ∀ j ∈ M.G i, x j = y j) :
    M.tap i x = M.tap i y := by
  funext w
  unfold tap
  split
  next l => exact congrArg (M.read _ w) (h _ (M.relay l).choose_spec.1)
  rfl

theorem tap_build {i : Fin n} {w : Wire k} (p : Bits 4) (z : Bits k)
    (l : Line M.G M.r (M.src w) i) : M.tap i (M.build p z) w = signal p z w := by
  have aux (j : Fin n) (hj : M.src w = j ∨ Hidden M.r j ∧ Line M.G M.r (M.src w) j) :
      M.read j w (M.build p z j) = signal p z w := by
    rcases hj with rfl|⟨h,t⟩
    · cases w with
      | inl a =>
        change M.read (M.r a) _ (M.build p z (M.r a)) = p a
        simp [read,build,M.vis,M.index_r]
      | inr a =>
        change M.read (M.s a) _ (M.build p z (M.s a)) = z a
        simp [read,build,M.hs,signal,src]
    · simp [read,h,build,t]
  rw [tap,dite_eq_left l]
  exact aux _ (M.relay l).choose_spec.2

def cnt (a : R) (x : M.State) : ℕ :=
  countD M.P.d a (fun b => M.tap (M.r a) x (.inl b)) +
  countH M.P.b a (fun j => M.tap (M.r a) x (.inr j))

theorem cnt_build (a : R) (p : Bits 4) (z : Bits k) :
    M.cnt a (M.build p z) = countD M.P.d a p + countH M.P.b a z := by
  unfold cnt countD countH
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    by_cases h : e.2 = a
    · have l := M.hd e he
      unfold D at l
      rw [h] at l
      simp only [signal,M.tap_build (w:=.inl e.1) p z l]
      rfl
    · simp [h]
  · apply sum_congr rfl
    intro j _
    by_cases h : (M.P.b j).1 = a ∨ (M.P.b j).2 = a
    · have l : Line M.G M.r (M.s j) (M.r a) := by
        rcases h with h|h
        · exact h ▸ (M.hb j).1
        · exact h ▸ (M.hb j).2
      simp only [signal,M.tap_build (w:=.inr j) p z l]
      rfl
    · simp only [h,false_and,ite_false]

-- At the source the coordinate is fair. Elsewhere copy it from a parent
-- when available, using false for unreachable coordinates.
def channel (i : Fin n) (x : M.State) (w : Wire k) (v : Bool) : ℚ :=
  if M.src w = i then 1/2 else if v = M.tap i x w then 1 else 0

def table (i : Fin n) (x : M.State) (v : M.V i) : ℚ :=
  if h : Hidden M.r i then ∏ w, M.channel i x w (M.memory h v w)
  else prob (M.cnt (M.index h) x) (M.bit h v)

theorem table_local (i : Fin n) (x y : M.State) (h : ∀ j ∈ M.G i, x j = y j) :
    M.table i x = M.table i y := by
  funext v
  by_cases f : Hidden M.r i
  · simp only [table,dite_eq_left f,channel,M.tap_local h]
  · have g := M.tap_local h
    rw [M.index_eq f] at g
    simp only [table,dite_eq_right f,cnt,g]

theorem table_norm (i : Fin n) (x : M.State) : ∑ v, M.table i x v = 1 := by
  by_cases h : Hidden M.r i
  · simp only [table,dite_eq_left h]
    rw [Fintype.sum_equiv (M.memory h) _ (fun u => ∏ w, M.channel i x w (u w)) (fun _ => rfl),
      ← Fintype.prod_sum]
    apply prod_eq_one
    intro w _
    rw [Fintype.sum_bool]
    unfold channel
    by_cases t : M.src w = i <;> cases e : M.tap i x w <;> norm_num [t]
  · simp only [table,dite_eq_right h]
    rw [Fintype.sum_equiv (M.bit h) _ (prob (M.cnt (M.index h) x)) (fun _ => rfl), Fintype.sum_bool]
    generalize M.cnt _ _ = m
    simp only [prob, ite_true, Bool.false_eq_true, ite_false, ← add_div]
    rw [show (1 : ℚ) + (1 + m) = 2 + m by ring, div_self]
    exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num) (Nat.cast_nonneg m))

theorem table_nn (i : Fin n) (x : M.State) (v : M.V i) : 0 ≤ M.table i x v := by
  unfold table
  split
  · apply prod_nonneg
    intro w _
    unfold channel
    split_ifs <;> norm_num
  · unfold prob
    split <;> positivity

def mass (cut : Bool) (x : M.State) : ℚ :=
  ∏ i, if cut = true ∧ i = M.r 0 then 1 else M.table i x (x i)

theorem hidden_build (p : Bits 4) (z : Bits k) (i : Fin n) (h : Hidden M.r i) :
    M.table i (M.build p z) (M.build p z i) =
    ∏ w, if M.src w = i then (1/2:ℚ) else 1 := by
  rw [table,dite_eq_left h]
  apply prod_congr rfl
  intro w _
  have e : M.memory h (M.build p z i) w =
      if M.src w = i ∨ Line M.G M.r (M.src w) i then signal p z w else false := by
    simp [build,h]
  rw [channel,e]
  by_cases f : M.src w = i
  · simp [f]
  by_cases g : Line M.G M.r (M.src w) i
  · simp [f,g,M.tap_build p z g]
  · simp [f,g,tap]

theorem mass_build (cut : Bool) (p : Bits 4) (z : Bits k) :
    M.mass cut (M.build p z) = wt M.P cut p z := by
  unfold mass wt
  rw [← prod_filter_mul_prod_filter_not univ (Hidden M.r)]
  congr 1
  · trans ∏ i ∈ univ.filter (Hidden M.r), ∏ w, if M.src w = i then (1/2:ℚ) else 1
    · apply prod_congr rfl
      intro i hi
      have h := (mem_filter.mp hi).2
      rw [ite_eq_right (fun e => h 0 e.2), M.hidden_build p z i h]
    rw [prod_comm,Fintype.prod_sum_type]
    have single (a : Fin n) :
        (∏ i ∈ univ.filter (Hidden M.r), if a = i then (1/2 : ℚ) else 1) =
        if Hidden M.r a then 1/2 else 1 := by
      rw [prod_ite_eq _ a (fun _ => (1/2:ℚ))]
      simp
    trans (∏ _a : R, (1:ℚ)) * ∏ _i : Fin k, (1/2:ℚ)
    · congr 1
      · apply prod_congr rfl
        intro a _
        exact (single (M.r a)).trans (ite_eq_right (M.vis a))
      · apply prod_congr rfl
        intro j _
        exact (single (M.s j)).trans (ite_eq_left (M.hs j))
    simp
  · symm
    apply prod_bij (fun a _ => M.r a)
    · intro a _
      exact mem_filter.mpr ⟨mem_univ _,M.vis a⟩
    · exact fun _ _ _ _ h => M.inj h
    · intro i hi
      have h := (mem_filter.mp hi).2
      exact ⟨_,mem_univ _,(M.index_eq h).symm⟩
    · intro a _
      have g : M.bit (M.vis a) (M.build p z (M.r a)) = p a := congrFun (M.obs_build p z) a
      simp only [table, dite_eq_right (M.vis a),M.index_r,g, M.cnt_build, ker,M.inj.eq_iff]

-- Induct in the DAG ranking. Every state of nonzero mass must agree with
-- the canonical state for its role and source bits, even after cutting T.
theorem canonical (acy : Acyclic M.G) (cut : Bool) (x : M.State) (hx : M.mass cut x ≠ 0) :
    x = M.build (M.obs x) (M.seeds x) := by
  obtain ⟨rank,hr⟩ := acy
  let y := M.build (M.obs x) (M.seeds x)
  funext i
  change x i = y i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases hi : Hidden M.r i
    · have ne := prod_ne_zero_iff.mp hx i (mem_univ _)
      rw [ite_eq_right (fun e => hi 0 e.2),table,dite_eq_left hi] at ne
      have te := M.tap_local (x:=x) (y:=y) (i:=i) fun j e => ih j (hr i j e)
      apply (M.memory hi).injective
      funext w
      have vy : M.memory hi (y i) w =
          if M.src w = i ∨ Line M.G M.r (M.src w) i then signal (M.obs x) (M.seeds x) w
          else false := by simp [y,build,hi]
      rw [vy]
      by_cases e : M.src w = i
      · rw [ite_eq_left (Or.inl e)]
        cases w with
        | inl a => exact (hi a e.symm).elim
        | inr a =>
          change M.s a = i at e
          subst i
          rfl
      · have nz := prod_ne_zero_iff.mp ne w (mem_univ _)
        rw [channel,ite_eq_right e] at nz
        have eq : M.memory hi (x i) w = M.tap i x w := by
          by_contra bad
          exact nz (ite_eq_right bad)
        rw [eq,te]
        by_cases t : Line M.G M.r (M.src w) i
        · rw [ite_eq_left (Or.inr t)]
          exact M.tap_build _ _ t
        · simp [tap,e,t]
    · obtain ⟨a,rfl⟩ := _root_.not_forall_not.mp hi
      apply (M.bit (M.vis a)).injective
      exact (congrFun (M.obs_build (M.obs x) (M.seeds x)) a).symm

theorem marg_mass (acy : Acyclic M.G) (cut : Bool) (S : Finset R) (x : M.State) :
    marg (M.mass cut) (S.image M.r) x = marg (law M.P cut) S (M.obs x) := by
  have test (y : M.State) :
      (∀ i ∈ S.image M.r, y i = x i) ↔ (∀ a ∈ S, M.obs y a = M.obs x a) := by
    simp only [obs,Equiv.apply_eq_iff_eq]
    constructor
    · exact fun h a ha => h _ (mem_image_of_mem _ ha)
    · intro h i hi
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
      exact h a ha
  unfold marg law
  rw [← sum_product']
  symm
  apply sum_bij_ne_zero (fun p _ _ => M.build p.1 p.2)
  · intro p hp _
    simp only [mem_product,mem_filter,mem_univ,true_and,and_true] at hp ⊢
    rw [test,M.obs_build]
    exact hp
  · intro p _ _ q _ _ e
    exact Prod.ext (by simpa using congrArg M.obs e) (by simpa using congrArg M.seeds e)
  · intro y hy ne
    have e := M.canonical acy cut y ne
    refine ⟨(M.obs y,M.seeds y),?_,?_,e.symm⟩
    · simp only [mem_product,mem_filter,mem_univ,true_and,and_true] at hy ⊢
      exact (test y).mp hy
    · change wt _ _ _ _ ≠ 0
      rw [← M.mass_build,← e]
      exact ne
  · exact fun p _ _ => (M.mass_build cut p.1 p.2).symm

-- Under each formula sum, only the coordinates in the image of the summed
-- roles may change. Restriction to the roles gives a bijection of the two
-- sets of summands, even when the same role is bound at several depths.
theorem eval_mass (acy : Acyclic M.G) (A : Formula R) (x : M.State) :
    (A.map M.r).eval (M.mass false) x = A.eval (law M.P false) (M.obs x) := by
  induction A generalizing x with
  | prob a S =>
    simp only [Formula.map, Formula.eval_prob,cond]
    rw [← image_singleton,← image_union,M.marg_mass acy, M.marg_mass acy]
  | mul A B h g =>
    simp only [Formula.map, Formula.eval_mul, h, g]
  | div A B h g =>
    simp only [Formula.map, Formula.eval_div, h, g]
  | sum S A h =>
    rw [Formula.map,Formula.eval_sum,Formula.eval_sum]
    have im (a : R) : M.r a ∈ S.image M.r ↔ a ∈ S := by
      simp [mem_image,M.inj.eq_iff]
    apply sum_bij (fun z _ => M.obs z)
    · intro z hz
      simp only [mem_filter,mem_univ,true_and] at hz ⊢
      intro a ha
      exact congrArg (M.bit (M.vis a)) (hz _ (fun e => ha ((im a).mp e)))
    · intro z hz u hu e
      simp only [mem_filter,mem_univ,true_and] at hz hu
      funext i
      by_cases f : i ∈ S.image M.r
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp f
        exact (M.bit (M.vis a)).injective (congrFun e a)
      · exact (hz _ f).trans (hu _ f).symm
    · intro p hp
      simp only [mem_filter,mem_univ,true_and] at hp
      let y := M.build p (M.seeds x)
      let z : M.State := fun i => if i ∈ S.image M.r then y i else x i
      refine ⟨z,?_,?_⟩
      · simp only [mem_filter,mem_univ,true_and]
        exact fun i f => ite_eq_right f
      · funext a
        by_cases f : a ∈ S
        · have e : z (M.r a) = y (M.r a) := ite_eq_left ((im a).mpr f)
          exact (congrArg (M.bit (M.vis a)) e).trans (congrFun (M.obs_build p _) a)
        · have e : z (M.r a) = x (M.r a) := ite_eq_right (mt (im a).mp f)
          exact (congrArg (M.bit (M.vis a)) e).trans (hp a f).symm
    · exact fun z _ => h z

end Net

-- Right continuity at zero, with just the closure properties needed below.
def Reg (f : ℝ → ℝ) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ t, 0 < t → t < d → |f t - f 0| < e

namespace Reg

variable {f g : ℝ → ℝ}

theorem const (c : ℝ) : Reg (fun _ => c) := by
  intro e he
  exact ⟨1,one_pos,fun _ _ _ => by simpa⟩

theorem arg : Reg (fun x => x) := by
  intro e he
  exact ⟨e,he,fun t ht h => by simpa [abs_of_pos ht]⟩

theorem add (hf : Reg f) (hg : Reg g) : Reg (fun t => f t + g t) := by
  intro e he
  obtain ⟨d,hd,u⟩ := hf (e/2) (by linarith)
  obtain ⟨b,hb,v⟩ := hg (e/2) (by linarith)
  refine ⟨min d b, lt_min hd hb, fun t ht h => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp h
  rw [show f t + g t - (f 0 + g 0) = (f t - f 0) + (g t - g 0) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  linarith [u t ht p,v t ht q]

theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun t => f t * g t) := by
  intro e he
  have a : 0 < |f 0| + 1 := by positivity
  have b : 0 < |g 0| + 1 := by positivity
  obtain ⟨d,hd,u⟩ := hf (min 1 (e/2 / (|g 0| + 1))) (by positivity)
  obtain ⟨c,hc,v⟩ := hg (e/2 / (|f 0| + 1)) (by positivity)
  refine ⟨min d c, lt_min hd hc, fun t ht h => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp h
  obtain ⟨m,l⟩ := lt_min_iff.mp (u t ht p)
  have r := (lt_div_iff₀ a).mp (v t ht q)
  have s := (lt_div_iff₀ b).mp l
  have t1 : |f t| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) (f 0)]
  rw [show f t * g t - f 0 * g 0 = (g t - g 0) * f t + (f t - f 0) * g 0 by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have t2 := mul_le_mul_of_nonneg_left t1 (abs_nonneg (g t - g 0))
  linarith [abs_nonneg (f t - f 0)]

theorem inv (hf : Reg f) (h : f 0 ≠ 0) : Reg (fun t => (f t)⁻¹) := by
  intro e he
  have p := abs_pos.mpr h
  obtain ⟨d,hd,u⟩ := hf (min (|f 0|/2) (e * (|f 0|/2 * |f 0|))) (by positivity)
  refine ⟨d,hd,fun t ht l => ?_⟩
  obtain ⟨v,w⟩ := lt_min_iff.mp (u t ht l)
  rw [abs_sub_comm] at v w
  have j : |f 0| / 2 < |f t| := by linarith [abs_sub_abs_le_abs_sub (f 0) (f t)]
  have y : 0 < |f t| := by linarith
  rw [inv_sub_inv (abs_pos.mp y) h,abs_div,abs_mul]
  exact (div_lt_iff₀ (mul_pos y p)).mpr
    (w.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right j p) he))

theorem div (hf : Reg f) (hg : Reg g) (h : g 0 ≠ 0) : Reg (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem eq_zero (hf : Reg f) (hg : Reg g) (h : ∀ t, 0 < t → t < 1 → f t = g t) :
    f 0 = g 0 := by
  by_contra ne
  have e := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨d,hd,u⟩ := hf (|f 0 - g 0| / 2) (by linarith)
  obtain ⟨b,hb,v⟩ := hg (|f 0 - g 0| / 2) (by linarith)
  obtain ⟨t,ht,l⟩ := exists_between (lt_min one_pos (lt_min hd hb))
  obtain ⟨lt1,m⟩ := lt_min_iff.mp l
  obtain ⟨p,q⟩ := lt_min_iff.mp m
  have r := u t ht p
  rw [h t ht lt1,abs_sub_comm] at r
  linarith [v t ht q,abs_sub_le (f 0) (g t) (g 0)]

theorem sum {ι : Type} (s : Finset ι) {A : ℝ → ι → ℝ} (h : ∀ i, Reg (fun t => A t i)) :
    Reg (fun t => ∑ i ∈ s, A t i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {A : ℝ → ι → ℝ} (h : ∀ i, Reg (fun t => A t i)) :
    Reg (fun t => ∏ i ∈ s, A t i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih
end Reg

namespace Net
variable (M : Net n k)

-- Mix the possibly deterministic table with uniform noise of weight t.
-- For 0 < t < 1 this gives a strictly positive model. At zero, all role
-- marginals remain positive, so all formula divisions are continuous there.
def row (t : ℝ) (i : Fin n) (x : M.State) (v : M.V i) : ℝ :=
  (1 - t) * (M.table i x v : ℝ) + t * (Fintype.card (M.V i) : ℝ)⁻¹

theorem card_pos (i : Fin n) : 0 < (Fintype.card (M.V i) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨M.build (fun _ => true) (fun _ => true) i⟩)

def mix (t : ℝ) (h : 0 < t) (l : t < 1) : Model M.G M.V where
  cpt := M.row t
  local_ i x y e := by funext v; simp only [row,M.table_local i x y e]
  pos i x v := by
    unfold row
    have q : 0 ≤ (M.table i x v : ℝ) := by exact_mod_cast M.table_nn i x v
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr l.le) q)
      (mul_pos h (inv_pos.mpr (M.card_pos i)))
  norm i x := by
    have e : ∑ v, (M.table i x v : ℝ) = 1 := by exact_mod_cast M.table_norm i x
    simp only [row,sum_add_distrib, ← mul_sum,e,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_inv_cancel₀ (M.card_pos i).ne']
    ring

def dist (cut : Bool) (t : ℝ) (x : M.State) : ℝ :=
  ∏ i, if cut = true ∧ i = M.r 0 then 1 else M.row t i x (x i)

theorem dist_zero (cut : Bool) :
    M.dist cut 0 = fun x => (M.mass cut x : ℝ) := by
  funext x
  simp [dist,row,mass,Rat.cast_prod,apply_ite]

theorem effect_mix (x : M.State) (t : ℝ) (h : 0 < t) (l : t < 1) :
    (M.mix t h l).effect (M.r 0) (M.r 1) x =
      marg (M.dist true t) (({0,1} : Finset R).image M.r) x := by
  have e (y : M.State) : M.dist true t y =
      ∏ i ∈ univ \ {M.r 0}, M.row t i y (y i) := by
    rw [sdiff_eq_filter,prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases f : i = M.r 0 <;> simp [f]
  simp only [Model.effect,Model.doJoint,marg, mix, e]
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro y _
  simp only [image_insert,image_singleton,forall_mem_insert,mem_singleton,forall_eq]
  split_ifs <;> first | rfl | tauto

theorem reg_marg (cut : Bool) (S : Finset (Fin n)) (x : M.State) :
    Reg (fun t => marg (M.dist cut t) S x) := by
  unfold marg
  apply Reg.sum
  intro y
  unfold dist
  apply Reg.prod
  intro i
  by_cases e : cut = true ∧ i = M.r 0
  · simp only [ite_eq_left e]
    exact .const _
  simp only [ite_eq_right e,row,show ∀ t : ℝ, 1 - t = 1 + (-1) * t from fun t => by ring]
  exact ((Reg.const 1).add ((Reg.const (-1)).mul Reg.arg) |>.mul (.const _)).add
    (Reg.arg.mul (.const _))

theorem pos_marg (acy : Acyclic M.G) (S : Finset R) (x : M.State) :
    0 < marg (M.dist false 0) (S.image M.r) x := by
  rw [M.dist_zero,marg_cast,M.marg_mass acy]
  suffices 0 < marg (law M.P false) S (M.obs x) by exact_mod_cast this
  unfold marg
  apply sum_pos _ ⟨M.obs x,by simp⟩
  intro p _
  unfold law
  apply sum_pos _ univ_nonempty
  intro z _
  unfold wt
  apply mul_pos (prod_pos (fun _ _ => by norm_num))
  apply prod_pos
  intro a _
  simp only [Bool.false_eq_true,false_and,ite_false,ker,prob]
  split <;> positivity

theorem reg_eval (acy : Acyclic M.G) (A : Formula R) (x : M.State) :
    Reg (fun t => (A.map M.r).eval (M.dist false t) x) ∧
    0 < (A.map M.r).eval (M.dist false 0) x := by
  induction A generalizing x with
  | prob a S =>
    simp only [Formula.map,Formula.eval_prob,cond,← image_singleton,← image_union]
    exact ⟨(M.reg_marg _ _ _).div (M.reg_marg _ _ _) (M.pos_marg acy _ _).ne',
      div_pos (M.pos_marg acy _ _) (M.pos_marg acy _ _)⟩
  | mul A B ha hb =>
    exact ⟨(ha x).1.mul (hb x).1,mul_pos (ha x).2 (hb x).2⟩
  | div A B ha hb =>
    exact ⟨(ha x).1.div (hb x).1 (hb x).2.ne',div_pos (ha x).2 (hb x).2⟩
  | sum S A ha =>
    rw [Formula.map]
    simp only [Formula.eval_sum]
    exact ⟨Reg.sum _ (fun i => (ha i).1),sum_pos (fun i _ => (ha i).2) ⟨x,by simp⟩⟩

theorem excludes (acy : Acyclic M.G)
    (valid : Formula.ValidAll M.G (F.map M.r) (M.r 0) (M.r 1)) : ¬ clash M.P := by
  let x := M.build (fun _ => true) (fun _ => false)
  have e := (M.reg_eval acy F x).1.eq_zero (M.reg_marg true (({0,1} : Finset R).image M.r) x)
    (by
      intro t h l
      rw [← M.effect_mix x t h l]
      have q : M.dist false t = (M.mix t h l).joint := by
        funext y
        simp [Model.joint,mix,dist]
      rw [q]
      exact valid M.size (M.mix t h l) x)
  rw [M.dist_zero,M.dist_zero,Formula.eval_cast,marg_cast,M.eval_mass acy,M.marg_mass acy] at e
  unfold x at e
  rw [M.obs_build] at e
  exact fun bad => bad (by exact_mod_cast e)

end Net
end

theorem forbid {G : Graph (Fin n)} {r : R → Fin n} (acy : Acyclic G)
    (hr : Function.Injective r) (valid : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {P : Pattern k} (bad : clash P) (hd : ∀ e ∈ P.d, D G r e.1 e.2)
    (hb : ∀ j, H G r (P.b j).1 (P.b j).2) : False := by
  unfold H at hb
  choose s hs ha hc using hb
  let M : Net n k := ⟨G,r,hr,P,s,hs,hd,fun j => ⟨ha j,hc j⟩⟩
  exact M.excludes acy valid bad

section
variable {G : Graph (Fin n)} {r : R → Fin n} {d b : List E}

def Avoid (F : R → R → Prop) (d : List E) := ∀ e ∈ d, ¬ F e.1 e.2

def passD (d : List E) (m : Mut 4) (Z : List R) (c : R → Fin 3) (a u : R) : Bool :=
  decide (u ∈ m.bar) || decide (a ∈ m.under) || decide (a ∈ Z) ||
    decide (c u = 0) || decide (c a = c u) || decide ((a,u) ∈ d)

def passH (b : List E) (m : Mut 4) (c : R → Fin 3) (a u : R) : Bool :=
  decide (a ∈ m.bar) || decide (u ∈ m.bar) || decide (c a = 0) ||
    decide (c u = 0) || decide (c a = c u) || decide ((a,u) ∈ b) || decide ((u,a) ∈ b)

-- The cut is specified by giving each role the left color, the right color,
-- or zero for roles outside the chosen ancestral superset.
-- passD and passH check that every potential violation of the coloring
-- belongs to one of the two lists of excluded paths and forks.
theorem via (hr : Function.Injective r) (hd : Avoid (D G r) d) (hb : Avoid (H G r) b)
    (m : Mut 4) (X Y Z : List R) (c : R → Fin 3)
    (cert : (∀ a ∈ X, c a = 1) ∧ (∀ a ∈ Y, c a = 2) ∧ (∀ a ∈ Z, c a ≠ 0) ∧
      (∀ a u, passD d m Z c a u = true) ∧ (∀ a u, passH b m c a u = true)) :
    (Crit.dsep m X Y Z).Holds G r := by
  obtain ⟨x,y,z,p,q⟩ := cert
  apply cut G r hr m X Y Z c x y z
  · intro a u j k l t e
    by_contra f
    have w := p a u
    simp [passD,j,k,l,t,f] at w
    exact hd (a,u) w e
  · intro a u j k l t e
    by_contra f
    have w := q a u
    simp [passH,j,k,l,t,f] at w
    rcases w with h|h
    · exact hb (a,u) h e
    · exact hb (u,a) h (Hsym e)

-- Each cover gives sufficient path and fork exclusions for a branch of C.
-- Only the four colors and finite lists in each certificate are computed.
-- The d-separations follow from cut on the original DAG.
theorem cover0 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,1),(3,1),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(0,1),(1,2),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inr (⟨via hr hd hb ⟨[],[0]⟩ [0] [1] [] ![1,2,1,1] (by decide +kernel),
          via hr hd hb ⟨[],[]⟩ [2] [1] [0] ![1,2,1,1] (by decide +kernel)⟩),
      Or.inr (Or.inl (via hr hd hb ⟨[],[]⟩ [3] [1] [0,2] ![1,2,1,1] (by decide +kernel)))⟩)

theorem cover1 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(3,2),(3,1),(0,2),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(0,1),(1,2),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,1] (by decide +kernel)⟩),
      Or.inr (Or.inl (via hr hd hb ⟨[],[]⟩ [3] [1] [0,2] ![1,2,1,1] (by decide +kernel)))⟩)

theorem cover2 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(0,1),(1,2),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,2] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,1] (by decide +kernel)⟩),
      Or.inr (Or.inl (via hr hd hb ⟨[],[]⟩ [3] [1] [0,2] ![1,2,1,1] (by decide +kernel)))⟩)

theorem cover3 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(3,2),(3,1),(0,2),(0,1),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,2,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,1] (by decide +kernel)⟩),
      Or.inr (Or.inl (via hr hd hb ⟨[],[]⟩ [3] [1] [0,2] ![1,2,2,1] (by decide +kernel)))⟩)

theorem cover4 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(3,2),(3,1),(0,2),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,1] (by decide +kernel)⟩),
      Or.inr (Or.inl (via hr hd hb ⟨[],[]⟩ [3] [1] [0,2] ![1,2,2,1] (by decide +kernel)))⟩)

theorem cover5 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,0),(2,1),(3,0),(3,1),(0,2),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r :=
  Or.inr (⟨via hr hd hb ⟨[2],[]⟩ [2] [3] [] ![2,2,1,2] (by decide +kernel),
      ⟨via hr hd hb ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2] (by decide +kernel),
        ⟨via hr hd hb ⟨[2],[0]⟩ [0] [1] [2] ![1,2,2,0] (by decide +kernel),
          via hr hd hb ⟨[0,2],[]⟩ [2] [1] [0] ![2,2,1,2] (by decide +kernel)⟩⟩⟩)

theorem cover6 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,0),(2,1),(3,0),(0,2),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inr (⟨via hr hd hb ⟨[2],[]⟩ [2] [3] [] ![2,2,1,2] (by decide +kernel),
      ⟨via hr hd hb ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2] (by decide +kernel),
        ⟨via hr hd hb ⟨[2],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel),
          via hr hd hb ⟨[0,2],[]⟩ [2] [1] [0] ![2,2,1,2] (by decide +kernel)⟩⟩⟩)

theorem cover7 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,0),(3,2),(3,0),(3,1),(0,2),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,0] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![2,0,1,2] (by decide +kernel))⟩)

theorem cover8 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,0),(3,2),(3,0),(0,2),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,3),(0,1)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![2,0,1,2] (by decide +kernel))⟩)

theorem cover9 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,2),(3,0),(0,3),(0,1),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inr (⟨via hr hd hb ⟨[],[0]⟩ [0] [1] [] ![1,2,1,2] (by decide +kernel),
          via hr hd hb ⟨[],[]⟩ [2] [1] [0] ![1,2,1,2] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![1,2,1,2] (by decide +kernel))⟩)

theorem cover10 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inr (⟨via hr hd hb ⟨[],[0]⟩ [0] [1] [] ![1,2,1,2] (by decide +kernel),
          via hr hd hb ⟨[],[]⟩ [2] [1] [0] ![1,2,1,2] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![1,0,1,2] (by decide +kernel))⟩)

theorem cover11 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,0] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![0,0,1,2] (by decide +kernel))⟩)

theorem cover12 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,0] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![0,0,1,2] (by decide +kernel))⟩)

theorem cover13 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(3,2),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,3),(0,1)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![0,0,1,2] (by decide +kernel))⟩)

theorem cover14 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(3,2),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,2] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![0,0,1,2] (by decide +kernel))⟩)

theorem cover15 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(0,2),(0,3),(0,1),(1,2),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,2] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel)⟩),
      Or.inr (Or.inr (⟨via hr hd hb ⟨[],[]⟩ [0] [3] [2] ![1,0,2,2] (by decide +kernel),
            via hr hd hb ⟨[],[]⟩ [2] [1] [0,3] ![1,2,1,1] (by decide +kernel)⟩))⟩)

theorem cover16 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,0] (by decide +kernel)⟩),
      Or.inl (via hr hd hb ⟨[],[]⟩ [2] [3] [] ![0,2,1,2] (by decide +kernel))⟩)

theorem cover17 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r :=
  Or.inr (⟨via hr hd hb ⟨[2],[]⟩ [2] [3] [] ![0,2,1,2] (by decide +kernel),
      ⟨via hr hd hb ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2] (by decide +kernel),
        ⟨via hr hd hb ⟨[2],[0]⟩ [0] [1] [2] ![1,2,2,0] (by decide +kernel),
          via hr hd hb ⟨[0,2],[]⟩ [2] [1] [0] ![2,2,1,2] (by decide +kernel)⟩⟩⟩)

theorem cover18 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r :=
  Or.inr (⟨via hr hd hb ⟨[2],[]⟩ [2] [3] [] ![0,0,1,2] (by decide +kernel),
      ⟨via hr hd hb ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2] (by decide +kernel),
        ⟨via hr hd hb ⟨[2],[0]⟩ [0] [1] [2] ![1,2,2,0] (by decide +kernel),
          via hr hd hb ⟨[0,2],[]⟩ [2] [1] [0] ![2,2,1,2] (by decide +kernel)⟩⟩⟩)

theorem cover19 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,0),(0,2),(0,3),(0,1),(1,2),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,2,2,2] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel)⟩),
      Or.inr (Or.inr (⟨via hr hd hb ⟨[],[]⟩ [0] [3] [2] ![1,2,2,2] (by decide +kernel),
            via hr hd hb ⟨[],[]⟩ [2] [1] [0,3] ![1,2,1,2] (by decide +kernel)⟩))⟩)

theorem cover20 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,3),(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,2),(0,3),(0,1),(1,2)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,2] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,2,2] (by decide +kernel)⟩),
      Or.inr (Or.inr (⟨via hr hd hb ⟨[],[]⟩ [0] [3] [2] ![1,0,2,2] (by decide +kernel),
            via hr hd hb ⟨[],[]⟩ [2] [1] [0,3] ![1,2,1,2] (by decide +kernel)⟩))⟩)

theorem cover21 (hr : Function.Injective r)
    (hd : Avoid (D G r) [(2,1),(3,2),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)])
    (hb : Avoid (H G r) [(2,3),(0,3),(0,1),(1,2),(1,3)]) : C.Holds G r :=
  Or.inl (⟨Or.inl (⟨via hr hd hb ⟨[0],[]⟩ [0] [2] [] ![1,0,2,0] (by decide +kernel),
          via hr hd hb ⟨[],[0]⟩ [0] [1] [2] ![1,2,1,2] (by decide +kernel)⟩),
      Or.inr (Or.inr (⟨via hr hd hb ⟨[],[]⟩ [0] [3] [2] ![1,0,1,2] (by decide +kernel),
            via hr hd hb ⟨[],[]⟩ [2] [1] [0,3] ![1,2,1,1] (by decide +kernel)⟩))⟩)

-- Exact rational inequalities on the binary patterns, checked by reduction.
theorem clash0 : clash (k:=1) ⟨[], ![(0,1)]⟩ := by decide +kernel
theorem clash1 : clash (k:=0) ⟨[(1,0)], ![]⟩ := by decide +kernel
theorem clash2 : clash (k:=0) ⟨[(2,3),(1,3)], ![]⟩ := by decide +kernel
theorem clash3 : clash (k:=1) ⟨[(2,3)], ![(1,3)]⟩ := by decide +kernel
theorem clash4 : clash (k:=1) ⟨[(1,2)], ![(2,3)]⟩ := by decide +kernel
theorem clash5 : clash (k:=2) ⟨[], ![(2,3),(1,2)]⟩ := by decide +kernel
theorem clash6 : clash (k:=1) ⟨[(1,3)], ![(2,3)]⟩ := by decide +kernel
theorem clash7 : clash (k:=2) ⟨[], ![(2,3),(1,3)]⟩ := by decide +kernel
theorem clash8 : clash (k:=0) ⟨[(2,1),(0,2)], ![]⟩ := by decide +kernel
theorem clash9 : clash (k:=0) ⟨[(2,1),(1,3)], ![]⟩ := by decide +kernel
theorem clash10 : clash (k:=0) ⟨[(3,2),(1,2)], ![]⟩ := by decide +kernel
theorem clash11 : clash (k:=1) ⟨[(3,2)], ![(1,2)]⟩ := by decide +kernel
theorem clash12 : clash (k:=0) ⟨[(3,0),(3,1)], ![]⟩ := by decide +kernel
theorem clash13 : clash (k:=0) ⟨[(3,0),(1,3)], ![]⟩ := by decide +kernel
theorem clash14 : clash (k:=1) ⟨[(3,0)], ![(1,3)]⟩ := by decide +kernel
theorem clash15 : clash (k:=1) ⟨[(3,1)], ![(0,3)]⟩ := by decide +kernel
theorem clash16 : clash (k:=0) ⟨[(3,1),(1,2)], ![]⟩ := by decide +kernel
theorem clash17 : clash (k:=0) ⟨[(0,2),(1,2)], ![]⟩ := by decide +kernel
theorem clash18 : clash (k:=1) ⟨[(0,2)], ![(1,2)]⟩ := by decide +kernel
theorem clash19 : clash (k:=1) ⟨[(1,2)], ![(0,2)]⟩ := by decide +kernel
theorem clash20 : clash (k:=2) ⟨[], ![(0,2),(1,2)]⟩ := by decide +kernel
theorem clash21 : clash (k:=0) ⟨[(0,1),(1,2)], ![]⟩ := by decide +kernel
theorem clash22 : clash (k:=0) ⟨[(1,2),(1,3)], ![]⟩ := by decide +kernel
theorem clash23 : clash (k:=1) ⟨[(1,2)], ![(1,3)]⟩ := by decide +kernel
theorem clash24 : clash (k:=1) ⟨[(1,3)], ![(1,2)]⟩ := by decide +kernel
theorem clash25 : clash (k:=0) ⟨[(2,3),(2,1),(3,1)], ![]⟩ := by decide +kernel
theorem clash26 : clash (k:=0) ⟨[(2,3),(3,1),(0,2)], ![]⟩ := by decide +kernel
theorem clash27 : clash (k:=0) ⟨[(2,3),(3,1),(0,3)], ![]⟩ := by decide +kernel
theorem clash28 : clash (k:=1) ⟨[(2,3),(3,1)], ![(1,2)]⟩ := by decide +kernel
theorem clash29 : clash (k:=1) ⟨[(2,1),(3,1)], ![(2,3)]⟩ := by decide +kernel
theorem clash30 : clash (k:=1) ⟨[(3,1),(0,2)], ![(2,3)]⟩ := by decide +kernel
theorem clash31 : clash (k:=2) ⟨[(3,1)], ![(2,3),(0,2)]⟩ := by decide +kernel
theorem clash32 : clash (k:=1) ⟨[(3,1),(0,3)], ![(2,3)]⟩ := by decide +kernel
theorem clash33 : clash (k:=0) ⟨[(2,0),(3,1),(0,3)], ![]⟩ := by decide +kernel
theorem clash34 : clash (k:=0) ⟨[(2,0),(0,3),(1,3)], ![]⟩ := by decide +kernel
theorem clash35 : clash (k:=1) ⟨[(2,0),(0,3)], ![(1,3)]⟩ := by decide +kernel
theorem clash36 : clash (k:=0) ⟨[(2,0),(0,1),(1,3)], ![]⟩ := by decide +kernel
theorem clash37 : clash (k:=0) ⟨[(2,1),(3,2),(3,1)], ![]⟩ := by decide +kernel
theorem clash38 : clash (k:=0) ⟨[(2,1),(3,2),(0,3)], ![]⟩ := by decide +kernel
theorem clash39 : clash (k:=1) ⟨[(2,1),(3,2)], ![(1,3)]⟩ := by decide +kernel
theorem clash40 : clash (k:=0) ⟨[(3,2),(3,1),(0,2)], ![]⟩ := by decide +kernel
theorem clash41 : clash (k:=1) ⟨[(3,2),(3,1)], ![(0,2)]⟩ := by decide +kernel
theorem clash42 : clash (k:=0) ⟨[(3,2),(0,2),(1,3)], ![]⟩ := by decide +kernel
theorem clash43 : clash (k:=1) ⟨[(3,2),(0,2)], ![(1,3)]⟩ := by decide +kernel
theorem clash44 : clash (k:=1) ⟨[(3,2),(1,3)], ![(0,2)]⟩ := by decide +kernel
theorem clash45 : clash (k:=2) ⟨[(3,2)], ![(0,2),(1,3)]⟩ := by decide +kernel
theorem clash46 : clash (k:=0) ⟨[(3,1),(0,2),(0,3)], ![]⟩ := by decide +kernel
theorem clash47 : clash (k:=1) ⟨[(3,1),(0,3)], ![(0,2)]⟩ := by decide +kernel
theorem clash48 : clash (k:=0) ⟨[(0,2),(0,3),(1,3)], ![]⟩ := by decide +kernel
theorem clash49 : clash (k:=1) ⟨[(0,2),(0,3)], ![(1,3)]⟩ := by decide +kernel
theorem clash50 : clash (k:=1) ⟨[(0,2),(1,3)], ![(0,3)]⟩ := by decide +kernel
theorem clash51 : clash (k:=2) ⟨[(0,2)], ![(0,3),(1,3)]⟩ := by decide +kernel
theorem clash52 : clash (k:=0) ⟨[(0,2),(0,1),(1,3)], ![]⟩ := by decide +kernel
theorem clash53 : clash (k:=1) ⟨[(0,3),(1,3)], ![(0,2)]⟩ := by decide +kernel
theorem clash54 : clash (k:=2) ⟨[(0,3)], ![(0,2),(1,3)]⟩ := by decide +kernel
theorem clash55 : clash (k:=1) ⟨[(0,1),(1,3)], ![(0,2)]⟩ := by decide +kernel
end

theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  by_contra no
  -- Validity rules out every joint occurrence of the paths and forks in
  -- one of the following patterns, by the same construction on G.
  have k0 (htyh : H G r 0 1) : False :=
    forbid acy hr hv clash0
      (List.forall_mem_nil _)
      (Fin.forall_fin_succ.mpr ⟨htyh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k1 (hyt : D G r 1 0) : False :=
    forbid acy hr hv clash1
      (List.forall_mem_cons.mpr ⟨hyt, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k2 (hab : D G r 2 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash2
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k3 (hab : D G r 2 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash3
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k4 (habh : H G r 2 3) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash4
      (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k5 (habh : H G r 2 3) (hyah : H G r 1 2) : False :=
    forbid acy hr hv clash5
      (List.forall_mem_nil _)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k6 (habh : H G r 2 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash6
      (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k7 (habh : H G r 2 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash7
      (List.forall_mem_nil _)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k8 (hay : D G r 2 1) (hta : D G r 0 2) : False :=
    forbid acy hr hv clash8
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k9 (hay : D G r 2 1) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash9
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k10 (hba : D G r 3 2) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash10
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k11 (hba : D G r 3 2) (hyah : H G r 1 2) : False :=
    forbid acy hr hv clash11
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k12 (hbt : D G r 3 0) (hby : D G r 3 1) : False :=
    forbid acy hr hv clash12
      (List.forall_mem_cons.mpr ⟨hbt, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k13 (hbt : D G r 3 0) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash13
      (List.forall_mem_cons.mpr ⟨hbt, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k14 (hbt : D G r 3 0) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash14
      (List.forall_mem_cons.mpr ⟨hbt, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k15 (hby : D G r 3 1) (htbh : H G r 0 3) : False :=
    forbid acy hr hv clash15
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨htbh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k16 (hby : D G r 3 1) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash16
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k17 (hta : D G r 0 2) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash17
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k18 (hta : D G r 0 2) (hyah : H G r 1 2) : False :=
    forbid acy hr hv clash18
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k19 (htah : H G r 0 2) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash19
      (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k20 (htah : H G r 0 2) (hyah : H G r 1 2) : False :=
    forbid acy hr hv clash20
      (List.forall_mem_nil _)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k21 (hty : D G r 0 1) (hya : D G r 1 2) : False :=
    forbid acy hr hv clash21
      (List.forall_mem_cons.mpr ⟨hty, (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k22 (hya : D G r 1 2) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash22
      (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k23 (hya : D G r 1 2) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash23
      (List.forall_mem_cons.mpr ⟨hya, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k24 (hyah : H G r 1 2) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash24
      (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k25 (hab : D G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False :=
    forbid acy hr hv clash25
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k26 (hab : D G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False :=
    forbid acy hr hv clash26
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k27 (hab : D G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash27
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k28 (hab : D G r 2 3) (hby : D G r 3 1) (hyah : H G r 1 2) : False :=
    forbid acy hr hv clash28
      (List.forall_mem_cons.mpr ⟨hab, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨hyah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k29 (habh : H G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False :=
    forbid acy hr hv clash29
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k30 (habh : H G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False :=
    forbid acy hr hv clash30
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k31 (habh : H G r 2 3) (hby : D G r 3 1) (htah : H G r 0 2) : False :=
    forbid acy hr hv clash31
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k32 (habh : H G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash32
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨habh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k33 (hat : D G r 2 0) (hby : D G r 3 1) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash33
      (List.forall_mem_cons.mpr ⟨hat, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k34 (hat : D G r 2 0) (htb : D G r 0 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash34
      (List.forall_mem_cons.mpr ⟨hat, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k35 (hat : D G r 2 0) (htb : D G r 0 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash35
      (List.forall_mem_cons.mpr ⟨hat, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k36 (hat : D G r 2 0) (hty : D G r 0 1) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash36
      (List.forall_mem_cons.mpr ⟨hat, (List.forall_mem_cons.mpr ⟨hty, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k37 (hay : D G r 2 1) (hba : D G r 3 2) (hby : D G r 3 1) : False :=
    forbid acy hr hv clash37
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k38 (hay : D G r 2 1) (hba : D G r 3 2) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash38
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k39 (hay : D G r 2 1) (hba : D G r 3 2) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash39
      (List.forall_mem_cons.mpr ⟨hay, (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k40 (hba : D G r 3 2) (hby : D G r 3 1) (hta : D G r 0 2) : False :=
    forbid acy hr hv clash40
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k41 (hba : D G r 3 2) (hby : D G r 3 1) (htah : H G r 0 2) : False :=
    forbid acy hr hv clash41
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k42 (hba : D G r 3 2) (hta : D G r 0 2) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash42
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k43 (hba : D G r 3 2) (hta : D G r 0 2) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash43
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k44 (hba : D G r 3 2) (htah : H G r 0 2) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash44
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k45 (hba : D G r 3 2) (htah : H G r 0 2) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash45
      (List.forall_mem_cons.mpr ⟨hba, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k46 (hby : D G r 3 1) (hta : D G r 0 2) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash46
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k47 (hby : D G r 3 1) (htah : H G r 0 2) (htb : D G r 0 3) : False :=
    forbid acy hr hv clash47
      (List.forall_mem_cons.mpr ⟨hby, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k48 (hta : D G r 0 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash48
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k49 (hta : D G r 0 2) (htb : D G r 0 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash49
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k50 (hta : D G r 0 2) (htbh : H G r 0 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash50
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htbh, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k51 (hta : D G r 0 2) (htbh : H G r 0 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash51
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨htbh, (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k52 (hta : D G r 0 2) (hty : D G r 0 1) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash52
      (List.forall_mem_cons.mpr ⟨hta, (List.forall_mem_cons.mpr ⟨hty, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)⟩)
      (Fin.forall_fin_zero.mpr trivial)
  have k53 (htah : H G r 0 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash53
      (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  have k54 (htah : H G r 0 2) (htb : D G r 0 3) (hybh : H G r 1 3) : False :=
    forbid acy hr hv clash54
      (List.forall_mem_cons.mpr ⟨htb, (List.forall_mem_nil _)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_succ.mpr ⟨hybh, (Fin.forall_fin_zero.mpr trivial)⟩)⟩)
  have k55 (htah : H G r 0 2) (hty : D G r 0 1) (hyb : D G r 1 3) : False :=
    forbid acy hr hv clash55
      (List.forall_mem_cons.mpr ⟨hty, (List.forall_mem_cons.mpr ⟨hyb, (List.forall_mem_nil _)⟩)⟩)
      (Fin.forall_fin_succ.mpr ⟨htah, (Fin.forall_fin_zero.mpr trivial)⟩)
  -- Failure of C would also rule out each of the cut certificates.
  have g0
      (hay : ¬ D G r 2 1) (hby : ¬ D G r 3 1) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3)
      (hybh : ¬ H G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover0 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hay, hby, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨htyh, hyah, hybh⟩
  have g1
      (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover1 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hba, hby, hta, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨htyh, hyah, hybh⟩
  have g2
      (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover2 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hby, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨htyh, hyah, hybh⟩
  have g3
      (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
      (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2) (hty : ¬ D G r 0 1)
      (htyh : ¬ H G r 0 1) (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover3 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hba, hby, hta, hty, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh, hybh⟩
  have g4
      (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
      (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover4 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hba, hby, hta, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh, hybh⟩
  have g5
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hat : ¬ D G r 2 0)
      (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1)
      (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover5 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hat, hay, hbt, hby, hta, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh, hyah⟩
  have g6
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hat : ¬ D G r 2 0)
      (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover6 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hat, hay, hbt, hta, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htbh, htyh, hyah⟩
  have g7
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hat : ¬ D G r 2 0)
      (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1)
      (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover7 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hat, hba, hbt, hby, hta, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh⟩
  have g8
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hat : ¬ D G r 2 0)
      (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover8 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hat, hba, hbt, hta, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htbh, htyh⟩
  have g9
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3)
      (htbh : ¬ H G r 0 3) (hty : ¬ D G r 0 1) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover9 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hba, hbt, htb, hty, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htbh, htyh, hyah⟩
  have g10
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3)
      (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
      (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover10 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hba, hbt, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htbh, htyh, hyah⟩
  have g11
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
      (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htb : ¬ D G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover11 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hba, hbt, hby, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh⟩
  have g12
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
      (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
      (htb : ¬ D G r 0 3) (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
      (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover12 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hba, hbt, hby, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htyh, hyah⟩
  have g13
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
      (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2)
      (htb : ¬ D G r 0 3) (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover13 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hba, hbt, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htbh, htyh⟩
  have g14
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hba : ¬ D G r 3 2)
      (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
      (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
      (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover14 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hba, hbt, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htbh, htyh, hyah⟩
  have g15
      (hay : ¬ D G r 2 1) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htb : ¬ D G r 0 3) (htbh : ¬ H G r 0 3)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3) (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover15 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hay, hbt, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨htah, htbh, htyh, hyah, hybh⟩
  have g16
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1)
      (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover16 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hba, hbt, hby, hta, htb, hty, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htyh, hyah⟩
  have g17
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover17 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hbt, hby, hta, htb, hty, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh, hyah⟩
  have g18
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
      (htah : ¬ H G r 0 2) (htb : ¬ D G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover18 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hbt, hby, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htyh, hyah⟩
  have g19
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2)
      (htb : ¬ D G r 0 3) (htbh : ¬ H G r 0 3) (hty : ¬ D G r 0 1)
      (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover19 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hbt, hta, htb, hty, hya, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htbh, htyh, hyah⟩
  have g20
      (hab : ¬ D G r 2 3) (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1)
      (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htah : ¬ H G r 0 2)
      (htb : ¬ D G r 0 3) (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1)
      (hya : ¬ D G r 1 2) (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover20 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hab, hay, hbt, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htah, htbh, htyh, hyah⟩
  have g21
      (habh : ¬ H G r 2 3) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2)
      (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
      (htbh : ¬ H G r 0 3) (htyh : ¬ H G r 0 1) (hya : ¬ D G r 1 2)
      (hyah : ¬ H G r 1 2) (hyb : ¬ D G r 1 3) (hybh : ¬ H G r 1 3)
      (hyt : ¬ D G r 1 0) : False := by
    apply no
    apply cover21 hr
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨hay, hba, hbt, hta, htb, hya, hyb, hyt⟩
    · simp only [Avoid,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
      exact ⟨habh, htbh, htyh, hyah, hybh⟩
  -- Resolve the two families of implications on path and fork propositions.
  -- Names such as hta refer to T → A and htah to a common source of T and A.
  exact
    Classical.byCases (p := D G r 1 3)
      (fun hyb =>
        have hya : ¬ D G r 1 2 := fun hya => k22 hya hyb
        Classical.byCases (p := D G r 0 2)
          (fun hta =>
            have htb : ¬ D G r 0 3 := fun htb => k48 hta htb hyb
            have hba : ¬ D G r 3 2 := fun hba => k42 hba hta hyb
            have hyah : ¬ H G r 1 2 := fun hyah => k18 hta hyah
            have hay : ¬ D G r 2 1 := fun hay => k8 hay hta
            have habh : ¬ H G r 2 3 := fun habh => k6 habh hyb
            have hty : ¬ D G r 0 1 := fun hty => k52 hta hty hyb
            have hab : ¬ D G r 2 3 := fun hab => k2 hab hyb
            have hbt : ¬ D G r 3 0 := fun hbt => k13 hbt hyb
            have htbh : ¬ H G r 0 3 := fun htbh => k50 hta htbh hyb
            have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
            have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
            g9 hab habh hay hba hbt htb htbh hty htyh hya hyah hyt)
          (fun hta =>
            have hyah : ¬ H G r 1 2 := fun hyah => k24 hyah hyb
            have hay : ¬ D G r 2 1 := fun hay => k9 hay hyb
            Classical.byCases (p := H G r 0 2)
              (fun htah =>
                have htb : ¬ D G r 0 3 := fun htb => k53 htah htb hyb
                have hbt : ¬ D G r 3 0 := fun hbt => k13 hbt hyb
                have hba : ¬ D G r 3 2 := fun hba => k44 hba htah hyb
                have habh : ¬ H G r 2 3 := fun habh => k6 habh hyb
                have hty : ¬ D G r 0 1 := fun hty => k55 htah hty hyb
                have hab : ¬ D G r 2 3 := fun hab => k2 hab hyb
                have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                have hby : D G r 3 1 := Classical.byContradiction fun hby => g16 hab habh hay hba hbt hby hta htb hty htyh hya hyah hyt
                have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                g9 hab habh hay hba hbt htb htbh hty htyh hya hyah hyt)
              (fun htah =>
                have hbt : ¬ D G r 3 0 := fun hbt => k13 hbt hyb
                have hab : ¬ D G r 2 3 := fun hab => k2 hab hyb
                have habh : ¬ H G r 2 3 := fun habh => k6 habh hyb
                have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                Classical.byCases (p := D G r 2 0)
                  (fun hat =>
                    have htb : ¬ D G r 0 3 := fun htb => k34 hat htb hyb
                    have hty : ¬ D G r 0 1 := fun hty => k36 hat hty hyb
                    have hby : D G r 3 1 := Classical.byContradiction fun hby => g17 hab habh hay hbt hby hta htah htb hty htyh hya hyah hyt
                    have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                    g19 hab habh hay hbt hta htah htb htbh hty htyh hya hyah hyt)
                  (fun hat =>
                    have hby : D G r 3 1 := Classical.byContradiction fun hby => g5 hab habh hat hay hbt hby hta htah htyh hya hyah hyt
                    have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                    g6 hab habh hat hay hbt hta htah htbh htyh hya hyah hyt))))
      (fun hyb =>
        Classical.byCases (p := D G r 3 1)
          (fun hby =>
            have hya : ¬ D G r 1 2 := fun hya => k16 hby hya
            Classical.byCases (p := D G r 0 2)
              (fun hta =>
                have htb : ¬ D G r 0 3 := fun htb => k46 hby hta htb
                have hba : ¬ D G r 3 2 := fun hba => k40 hba hby hta
                have habh : ¬ H G r 2 3 := fun habh => k30 habh hby hta
                have hab : ¬ D G r 2 3 := fun hab => k26 hab hby hta
                have hbt : ¬ D G r 3 0 := fun hbt => k12 hbt hby
                have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                have hyah : ¬ H G r 1 2 := fun hyah => k18 hta hyah
                have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                have hay : ¬ D G r 2 1 := fun hay => k8 hay hta
                have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                g10 hab habh hay hba hbt htb htbh htyh hya hyah hyb hyt)
              (fun hta =>
                Classical.byCases (p := D G r 0 3)
                  (fun htb =>
                    have htah : ¬ H G r 0 2 := fun htah => k47 hby htah htb
                    have hab : ¬ D G r 2 3 := fun hab => k27 hab hby htb
                    have habh : ¬ H G r 2 3 := fun habh => k32 habh hby htb
                    have hat : ¬ D G r 2 0 := fun hat => k33 hat hby htb
                    have hbt : ¬ D G r 3 0 := fun hbt => k12 hbt hby
                    Classical.byCases (p := D G r 3 2)
                      (fun hba =>
                        have hay : ¬ D G r 2 1 := fun hay => k37 hay hba hby
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                        have hyah : ¬ H G r 1 2 := fun hyah => k11 hba hyah
                        g6 hab habh hat hay hbt hta htah htbh htyh hya hyah hyt)
                      (fun hba =>
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                        g8 hab habh hat hba hbt hta htah htbh htyh hya hyb hyt))
                  (fun htb =>
                    Classical.byCases (p := H G r 2 3)
                      (fun habh =>
                        have hyah : ¬ H G r 1 2 := fun hyah => k5 habh hyah
                        have hybh : ¬ H G r 1 3 := fun hybh => k7 habh hybh
                        have hay : ¬ D G r 2 1 := fun hay => k29 habh hay hby
                        have htah : ¬ H G r 0 2 := fun htah => k31 habh hby htah
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have hbt : ¬ D G r 3 0 := fun hbt => k12 hbt hby
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                        g15 hay hbt hta htah htb htbh htyh hya hyah hyb hybh hyt)
                      (fun habh =>
                        have hbt : ¬ D G r 3 0 := fun hbt => k12 hbt hby
                        Classical.byCases (p := D G r 3 2)
                          (fun hba =>
                            have hay : ¬ D G r 2 1 := fun hay => k37 hay hba hby
                            have htah : ¬ H G r 0 2 := fun htah => k41 hba hby htah
                            have hyah : ¬ H G r 1 2 := fun hyah => k11 hba hyah
                            have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                            have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                            have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                            have hab : D G r 2 3 := Classical.byContradiction fun hab => g20 hab habh hay hbt hta htah htb htbh htyh hya hyah hyb hyt
                            have hybh : ¬ H G r 1 3 := fun hybh => k3 hab hybh
                            g15 hay hbt hta htah htb htbh htyh hya hyah hyb hybh hyt)
                          (fun hba =>
                            Classical.byCases (p := D G r 2 3)
                              (fun hab =>
                                have hyah : ¬ H G r 1 2 := fun hyah => k28 hab hby hyah
                                have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                                have hay : ¬ D G r 2 1 := fun hay => k25 hab hay hby
                                have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                                have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                                have hybh : ¬ H G r 1 3 := fun hybh => k3 hab hybh
                                g21 habh hay hba hbt hta htb htbh htyh hya hyah hyb hybh hyt)
                              (fun hab =>
                                have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                                have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                                have htbh : ¬ H G r 0 3 := fun htbh => k15 hby htbh
                                have hyah : H G r 1 2 := Classical.byContradiction fun hyah => g14 hab habh hba hbt hta htb htbh htyh hya hyah hyb hyt
                                have htah : ¬ H G r 0 2 := fun htah => k20 htah hyah
                                g13 hab habh hba hbt hta htah htb htbh htyh hya hyb hyt))))))
          (fun hby =>
            Classical.byCases (p := H G r 1 3)
              (fun hybh =>
                have hya : ¬ D G r 1 2 := fun hya => k23 hya hybh
                Classical.byCases (p := D G r 0 2)
                  (fun hta =>
                    have hba : ¬ D G r 3 2 := fun hba => k43 hba hta hybh
                    have htb : ¬ D G r 0 3 := fun htb => k49 hta htb hybh
                    have hyah : ¬ H G r 1 2 := fun hyah => k18 hta hyah
                    have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                    have hay : ¬ D G r 2 1 := fun hay => k8 hay hta
                    have hab : ¬ D G r 2 3 := fun hab => k3 hab hybh
                    have hbt : ¬ D G r 3 0 := fun hbt => k14 hbt hybh
                    have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                    have htbh : ¬ H G r 0 3 := fun htbh => k51 hta htbh hybh
                    have habh : ¬ H G r 2 3 := fun habh => k7 habh hybh
                    g10 hab habh hay hba hbt htb htbh htyh hya hyah hyb hyt)
                  (fun hta =>
                    have habh : ¬ H G r 2 3 := fun habh => k7 habh hybh
                    Classical.byCases (p := D G r 3 2)
                      (fun hba =>
                        have htah : ¬ H G r 0 2 := fun htah => k45 hba htah hybh
                        have hay : ¬ D G r 2 1 := fun hay => k39 hay hba hybh
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have hab : ¬ D G r 2 3 := fun hab => k3 hab hybh
                        have hbt : ¬ D G r 3 0 := fun hbt => k14 hbt hybh
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have hyah : ¬ H G r 1 2 := fun hyah => k11 hba hyah
                        have htb : D G r 0 3 := Classical.byContradiction fun htb => g18 hab habh hay hbt hby hta htah htb htyh hya hyah hyb hyt
                        have hat : ¬ D G r 2 0 := fun hat => k35 hat htb hybh
                        g5 hab habh hat hay hbt hby hta htah htyh hya hyah hyt)
                      (fun hba =>
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have hab : ¬ D G r 2 3 := fun hab => k3 hab hybh
                        have hbt : ¬ D G r 3 0 := fun hbt => k14 hbt hybh
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        Classical.byCases (p := D G r 0 3)
                          (fun htb =>
                            have htah : ¬ H G r 0 2 := fun htah => k54 htah htb hybh
                            have hat : ¬ D G r 2 0 := fun hat => k35 hat htb hybh
                            g7 hab habh hat hba hbt hby hta htah htyh hya hyb hyt)
                          (fun htb =>
                            have htah : H G r 0 2 := Classical.byContradiction fun htah => g11 hab habh hba hbt hby hta htah htb htyh hya hyb hyt
                            have hyah : ¬ H G r 1 2 := fun hyah => k20 htah hyah
                            g12 hab habh hba hbt hby hta htb htyh hya hyah hyb hyt))))
              (fun hybh =>
                Classical.byCases (p := D G r 1 2)
                  (fun hya =>
                    have hta : ¬ D G r 0 2 := fun hta => k17 hta hya
                    have hba : ¬ D G r 3 2 := fun hba => k10 hba hya
                    have htah : ¬ H G r 0 2 := fun htah => k19 htah hya
                    have habh : ¬ H G r 2 3 := fun habh => k4 habh hya
                    have hty : ¬ D G r 0 1 := fun hty => k21 hty hya
                    have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                    have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                    g3 habh hba hby hta htah hty htyh hyb hybh hyt)
                  (fun hya =>
                    Classical.byCases (p := H G r 1 2)
                      (fun hyah =>
                        have hta : ¬ D G r 0 2 := fun hta => k18 hta hyah
                        have hba : ¬ D G r 3 2 := fun hba => k11 hba hyah
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have htah : ¬ H G r 0 2 := fun htah => k20 htah hyah
                        have habh : ¬ H G r 2 3 := fun habh => k5 habh hyah
                        g4 habh hba hby hta htah htyh hya hyb hybh hyt)
                      (fun hyah =>
                        have hyt : ¬ D G r 1 0 := fun hyt => k1 hyt
                        have htyh : ¬ H G r 0 1 := fun htyh => k0 htyh
                        have hay : D G r 2 1 := Classical.byContradiction fun hay => g0 hay hby htyh hya hyah hyb hybh hyt
                        have hta : ¬ D G r 0 2 := fun hta => k8 hay hta
                        have hba : D G r 3 2 := Classical.byContradiction fun hba => g1 hba hby hta htyh hya hyah hyb hybh hyt
                        have htb : ¬ D G r 0 3 := fun htb => k38 hay hba htb
                        g2 hby hta htb htyh hya hyah hyb hybh hyt)))))

end IdTheory.Discovered.Shape32

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.C :=
  IdTheory.Discovered.Shape32.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape32.necessary

#print axioms IdTheory.Discovered.Shape32.necessary
