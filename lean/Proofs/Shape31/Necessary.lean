import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape31

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | b) P(y | a, b, t))) / ((sum_{b, y} P(b | a) P(t | b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {B} | {T, A} in G)) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))))
/- We use two path predicates on the binding. Arrow is a directed path,
and Fork is a pair of directed paths from a common source outside the
binding. In both cases every internal vertex lies outside the binding.
A cut assigns two disjoint sets of roles to opposite sides. Each side
expands to the hidden vertices that feed it. The absence of crossing
forks keeps the expansions disjoint. Closure under parents, except at
the conditioning set, then gives separation by moralization. -/
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev R := Fin 4
abbrev X := R → Bool
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ¬ ∃ j, r j = i

/-- A nonempty directed path whose internal nodes are outside the binding. -/
inductive Link (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | direct {j} : i ∈ G j → Link G r i j
  | step {j k} : Link G r i j → Hidden r j → j ∈ G k → Link G r i k

def Arrow (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  Link G r (r a) (r b)

def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Link G r i (r a) ∧ Link G r i (r b)

theorem Fork.rev {a b : R} : Fork G r a b → Fork G r b a := by
  rintro ⟨i,h,f,g⟩
  exact ⟨i,h,g,f⟩

theorem Link.pre {i j k : Fin n} (e : i ∈ G j) (hj : Hidden r j)
    (h : Link G r j k) : Link G r i k := by
  induction h with
  | direct f => exact .step (.direct e) hj f
  | step _ a b ih => exact .step ih a b

def zone (G : Graph (Fin n)) (r : R → Fin n) (L : Finset R) (i : Fin n) :=
  (∃ a ∈ L, r a = i) ∨ (Hidden r i ∧ ∃ a ∈ L, Link G r i (r a))

def ClosedSide (G : Graph (Fin n)) (r : R → Fin n) (U Z L : Finset R) :=
  ∀ a ∈ L, ∀ b, b ∉ L → b ∉ Z → b ∉ U → ¬ Arrow G r b a

theorem zone_up {L Z U : Finset R} (cl : ClosedSide G r U Z L)
    {i j : Fin n} (hi : zone G r L i)
    (e : j ∈ under G (U.image r) i) (hj : j ∉ Z.image r) : zone G r L j := by
  obtain ⟨p,q⟩ := mem_sdiff.mp e
  have w : ∃ a ∈ L, Link G r j (r a) := by
    rcases hi with ⟨a,ha,rfl⟩ | ⟨h,a,ha,f⟩
    · exact ⟨a,ha,.direct p⟩
    · exact ⟨a,ha,f.pre p h⟩
  by_cases h : Hidden r j
  · exact .inr ⟨h,w⟩
  obtain ⟨b,rfl⟩ := not_not.mp h
  obtain ⟨a,ha,f⟩ := w
  exact .inl ⟨b, by
    by_contra hn
    exact cl a ha b hn (fun t => hj (mem_image_of_mem r t))
      (fun t => q (mem_image_of_mem r t)) f, rfl⟩

theorem anc_ind {H : Graph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Prop}
    (h : ∀ i ∈ S, p i) (e : ∀ i j, p i → j ∈ H i → p j) :
    ∀ i ∈ ancestors H S, p i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with a | a
    · exact ih i a
    simp only [mem_filter] at a
    obtain ⟨j,hj,d⟩ := a.2
    exact e j i (ih j hj) d

theorem noAnc (hr : Function.Injective r) {L : Finset R}
    (ha : 2 ∈ L) (ht : 0 ∉ L) (cl : ClosedSide G r ∅ ∅ L) :
    r 0 ∉ ancestors G {r 2} := by
  intro h
  have s : zone G r L (r 0) := by
    apply anc_ind (p := zone G r L) _ _ _ h
    · simpa using (show zone G r L (r 2) from .inl ⟨2,ha,rfl⟩)
    · intro i j hi e
      exact zone_up cl hi (by simpa using e) (by simp)
  rcases s with ⟨a,ha',eq⟩ | ⟨f,_⟩
  · exact ht (hr eq ▸ ha')
  · exact f ⟨0,rfl⟩

theorem sepDir {H : Graph (Fin n)} {S T Z : Finset (Fin n)} {p q : Fin n → Prop}
    (start : ∀ i ∈ S, p i) (stop : ∀ i ∈ T, q i) (block : ∀ i ∈ Z, p i ∨ q i)
    (up : ∀ i j, p i → j ∈ H i → j ∉ Z → p j)
    (uq : ∀ i j, q i → j ∈ H i → j ∉ Z → q j)
    (dis : ∀ i, p i → q i → False) : DSepDir H S T Z := by
  let A := ancestors H (S ∪ T ∪ Z)
  have col : ∀ i ∈ A, p i ∨ q i := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with h|h
      · exact (mem_union.mp h).imp (start i) (stop i)
      · exact block i h
    · intro i j hi e
      by_cases h : j ∈ Z
      · exact block j h
      exact hi.imp (fun f => up i j f e h) (fun f => uq i j f e h)
  have reach (k : ℕ) : ∀ i ∈ (addNeighbours H A Z)^[k] (S \ Z), p i ∧ i ∉ Z := by
    induction k with
    | zero =>
      intro i hi
      exact ⟨start i (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with a|a
      · exact ih j a
      simp only [mem_filter] at a
      obtain ⟨nz,i,hi,_,aj,e⟩ := a.2
      obtain ⟨pi,ni⟩ := ih i hi
      refine ⟨?_,nz⟩
      rcases e with e|e|⟨c,hc,f,g⟩
      · exact up i j pi e nz
      · exact (col j aj).resolve_right fun t => dis i pi (uq j i t e ni)
      · exact up c j ((col c hc).resolve_right fun t => dis i pi (uq c i t f ni)) g nz
  exact disjoint_left.mpr fun {i} hi hj =>
    dis i (reach _ i hi).1 (stop i (mem_sdiff.mp hj).1)

theorem cut (hr : Function.Injective r) {U S T Z L M : Finset R}
    (hs : S ⊆ L) (ht : T ⊆ M) (hz : Z ⊆ L ∪ M) (hd : Disjoint L M)
    (hl : ClosedSide G r U Z L) (hm : ClosedSide G r U Z M)
    (hf : ∀ i ∈ L, ∀ j ∈ M, ¬ Fork G r i j) :
    DSep (under G (U.image r)) (S.image r) (T.image r) (Z.image r) := by
  have incl {B D : Finset R} (h : B ⊆ D) : ∀ i ∈ B.image r, zone G r D i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact .inl ⟨a,h ha,rfl⟩
  have bl : ∀ i ∈ Z.image r, zone G r L i ∨ zone G r M i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (mem_union.mp (hz ha)).imp (fun h => .inl ⟨a,h,rfl⟩) (fun h => .inl ⟨a,h,rfl⟩)
  have dis : ∀ i, zone G r L i → zone G r M i → False := by
    rintro i (⟨a,ha,rfl⟩|⟨p,a,ha,f⟩) (⟨b,hb,e⟩|⟨q,b,hb,g⟩)
    · exact disjoint_left.mp hd ha (hr e ▸ hb)
    · exact q ⟨a,rfl⟩
    · exact p ⟨b,e⟩
    · exact hf a ha b hb ⟨i,p,f,g⟩
  exact ⟨sepDir (incl hs) (incl ht) bl (fun _ _ => zone_up hl) (fun _ _ => zone_up hm) dis,
    sepDir (incl ht) (incl hs) (fun i hi => (bl i hi).symm)
      (fun _ _ => zone_up hm) (fun _ _ => zone_up hl) (fun i q p => dis i p q)⟩

end

/- Realization on the original DAG. Allocate one Boolean coordinate per
role and one per independent source bit. Several bits can originate
at the same vertex. A hidden vertex stores the coordinates that reach
it along paths with hidden interiors and sets the others to false.
The function put constructs the entire assignment from the role
values and the independent bits.

Rows are first specified on these assignments. Agreement at the parents
forces agreement of every received coordinate (signal), hence of the
rows. The selection in raw extends the rows to arbitrary parent inputs. -/
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

abbrev Hbits (m : ℕ) := Fin m → Bool
abbrev Wire (m : ℕ) := R ⊕ Fin m
abbrev Packet (m : ℕ) := Wire m → Bool
def origin (r : R → Fin n) (s : Fin m → Fin n) : Wire m → Fin n := Sum.elim r s
def bit (x : X) (h : Hbits m) : Packet m := Sum.elim x h

structure Layout (G : Graph (Fin n)) (r : R → Fin n) (m : ℕ) where
  inj : Function.Injective r
  src : Fin m → Fin n
  sh : ∀ k, Hidden r (src k)
  card : Fin n → ℕ
  obs : ∀ a, Fin (card (r a)) ≃ Bool
  hid : ∀ i, Hidden r i → Fin (card i) ≃ Packet m

theorem layoutExists (G : Graph (Fin n)) (hr : Function.Injective r)
    (s : Fin m → Fin n) (hs : ∀ k, Hidden r (s k)) :
    ∃ l : Layout G r m, l.src = s := by
  classical
  let c := fun i => if Hidden r i then Fintype.card (Packet m) else Fintype.card Bool
  refine ⟨⟨hr,s,hs,c,fun a => ?_,fun i hi => ?_⟩,rfl⟩
  · have e : c (r a) = Fintype.card Bool := ite_eq_right (fun h => h ⟨a,rfl⟩)
    exact (finCongr e).trans (Fintype.equivFin Bool).symm
  · have e : c i = Fintype.card (Packet m) := ite_eq_left hi
    exact (finCongr e).trans (Fintype.equivFin _).symm

abbrev Kernel (m : ℕ) := R → X → Hbits m → Bool → ℝ
structure Fits (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n)
    (K : Kernel m) : Prop where
  loc : ∀ a x h x' h', (∀ w, Link G r (origin r s w) (r a) →
    bit x h w = bit x' h' w) → K a x h = K a x' h'
  pos : ∀ a x h b, 0 < K a x h b
  norm : ∀ a x h, ∑ b, K a x h b = 1

namespace Layout
variable (l : Layout G r m)
abbrev V (i : Fin n) := Fin (l.card i)
abbrev State := ∀ i, l.V i
abbrev Pair (m : ℕ) := X × Hbits m

open Classical in
def pkt (p : Pair m) (i : Fin n) : Packet m := fun w =>
  if origin r l.src w = i ∨ Link G r (origin r l.src w) i then bit p.1 p.2 w else false

open Classical in
def put (p : Pair m) (i : Fin n) : l.V i :=
  if h : Hidden r i then (l.hid i h).symm (l.pkt p i)
  else
    let a := Classical.choose (not_not.mp h)
    let e : r a = i := Classical.choose_spec (not_not.mp h)
    e ▸ (l.obs a).symm (p.1 a)

theorem put_hid (p : Pair m) {i} (hi : Hidden r i) :
    l.put p i = (l.hid i hi).symm (l.pkt p i) := dite_eq_left hi

theorem put_obs (p : Pair m) (a : R) :
    l.put p (r a) = (l.obs a).symm (p.1 a) := by
  have h : ¬ Hidden r (r a) := fun f => f ⟨a,rfl⟩
  rw [put, dite_eq_right h]
  generalize_proofs e
  generalize hb : Classical.choose (not_not.mp h) = b at *
  have : b = a := l.inj (hb ▸ Classical.choose_spec (not_not.mp h))
  clear hb
  subst b
  rfl

def readX (z : l.State) : X := fun a => l.obs a (z (r a))
def readH (z : l.State) : Hbits m := fun k =>
  l.hid (l.src k) (l.sh k) (z (l.src k)) (.inr k)

@[simp] theorem read_put (p : Pair m) : l.readX (l.put p) = p.1 := by
  funext a
  simp [readX,put_obs]

theorem put_inj : Function.Injective l.put := by
  have aux (p : Pair m) : l.readH (l.put p) = p.2 := by
    funext k
    simp [readH,put_hid l p (l.sh k),pkt,origin,bit]
  intro p q e
  exact Prod.ext (by simpa using congrArg l.readX e) (by simpa [aux] using congrArg l.readH e)

def Matches (i : Fin n) (z : l.State) (p : Pair m) :=
  ∀ j ∈ G i, z j = l.put p j

theorem signal {p q : Pair m} {i : Fin n} (h : l.Matches i (l.put p) q)
    (w : Wire m) (f : Link G r (origin r l.src w) i) :
    bit p.1 p.2 w = bit q.1 q.2 w := by
  have aux (j) (hj : Hidden r j) (e : j ∈ G i)
      (g : origin r l.src w = j ∨ Link G r (origin r l.src w) j) :
      bit p.1 p.2 w = bit q.1 q.2 w := by
    have t := h j e
    rw [l.put_hid _ hj, l.put_hid _ hj] at t
    have eq := congrFun ((l.hid j hj).symm.injective t) w
    simpa only [pkt,ite_eq_left g] using eq
  cases f with
  | direct e =>
    cases w with
    | inl a =>
      have t := h (r a) e
      rw [put_obs,put_obs] at t
      exact (l.obs a).symm.injective t
    | inr k => exact aux _ (l.sh k) e (.inl rfl)
  | step g hj e => exact aux _ hj e (.inr g)

def coin (i : Fin n) (p : Pair m) (w : Wire m) (b : Bool) : ℝ :=
  if origin r l.src w = i then 1/2 else if b = l.pkt p i w then 1 else 0

open Classical in
def row (K : Kernel m) (i : Fin n) (p : Pair m) (v : l.V i) : ℝ :=
  if h : Hidden r i then ∏ w, l.coin i p w (l.hid i h v w)
  else
    let a := Classical.choose (not_not.mp h)
    let e : r a = i := Classical.choose_spec (not_not.mp h)
    K a p.1 p.2 (l.obs a (e.symm ▸ v))

theorem row_hid (K : Kernel m) (p : Pair m) {i} (hi : Hidden r i) (v : l.V i) :
    l.row K i p v = ∏ w, l.coin i p w (l.hid i hi v w) := dite_eq_left hi

theorem row_obs (K : Kernel m) (p : Pair m) (a : R) (v : l.V (r a)) :
    l.row K (r a) p v = K a p.1 p.2 (l.obs a v) := by
  have h : ¬ Hidden r (r a) := fun f => f ⟨a,rfl⟩
  rw [row, dite_eq_right h]
  generalize_proofs e
  generalize hb : Classical.choose (not_not.mp h) = b at *
  have : b = a := l.inj (hb ▸ Classical.choose_spec (not_not.mp h))
  clear hb
  subst b
  rfl

theorem classify (i : Fin n) : Hidden r i ∨ ∃ a, r a = i :=
  or_iff_not_imp_left.mpr not_not.mp

variable {K : Kernel m}
theorem row_eq (fit : Fits G r l.src K) {p q : Pair m} {i : Fin n}
    (h : l.Matches i (l.put p) q) : l.row K i p = l.row K i q := by
  funext v
  rcases classify (r := r) i with hi|⟨a,rfl⟩
  · rw [row_hid _ _ _ hi,row_hid _ _ _ hi]
    refine prod_congr rfl fun w _ => ?_
    by_cases e : origin r l.src w = i
    · simp [coin,e]
    by_cases f : Link G r (origin r l.src w) i
    · simp [coin,pkt,f,l.signal h w f]
    · simp [coin,pkt,e,f]
  · rw [row_obs,row_obs,fit.loc a _ _ _ _ (l.signal h)]

theorem row_norm (fit : Fits G r l.src K) (i : Fin n) (p : Pair m) :
    ∑ v, l.row K i p v = 1 := by
  rcases classify (r := r) i with hi|⟨a,rfl⟩
  · simp only [l.row_hid _ _ hi]
    rw [Equiv.sum_comp (l.hid i hi) (fun z => ∏ w, l.coin i p w (z w)), ← Fintype.prod_sum]
    refine prod_eq_one fun w _ => ?_
    rw [Fintype.sum_bool]
    cases e : l.pkt p i w <;> by_cases h : origin r l.src w = i <;> norm_num [coin,e,h]
  · simp only [row_obs]
    rw [Equiv.sum_comp (l.obs a) (K a p.1 p.2)]
    exact fit.norm _ _ _

theorem row_nn (fit : Fits G r l.src K) (i : Fin n) (p : Pair m) (v : l.V i) :
    0 ≤ l.row K i p v := by
  rcases classify (r := r) i with hi|⟨a,rfl⟩
  · rw [row_hid _ _ _ hi]
    apply prod_nonneg
    intro w _
    unfold coin
    split_ifs <;> norm_num
  · rw [row_obs]
    exact (fit.pos _ _ _ _).le

open Classical in
def select (i : Fin n) (z : l.State) : Pair m :=
  if h : ∃ p, l.Matches i z p then h.choose else default

def raw (K : Kernel m) (i : Fin n) (z : l.State) := l.row K i (l.select i z)

theorem raw_loc (K : Kernel m) (i : Fin n) (z z' : l.State)
    (e : ∀ j ∈ G i, z j = z' j) : l.raw K i z = l.raw K i z' := by
  have he : l.Matches i z = l.Matches i z' := by
    funext p
    exact propext ⟨fun f j hj => (e j hj).symm.trans (f j hj),
      fun f j hj => (e j hj).trans (f j hj)⟩
  unfold raw select
  rw [he]

theorem raw_put (fit : Fits G r l.src K) (i : Fin n) (p : Pair m) :
    l.raw K i (l.put p) = l.row K i p := by
  symm
  apply l.row_eq fit
  have h : ∃ q, l.Matches i (l.put p) q := ⟨p,fun _ _ => rfl⟩
  rw [select,dite_eq_left h]
  exact h.choose_spec
end Layout
end

/- The flag d switches between observation and fixing treatment to true.
Induction on a topological ranking shows that all nonzero mass is in
the range of put. Its injectivity and the product over hidden vertices
then give the same role margins as the finite mixture law. -/
noncomputable section
set_option maxHeartbeats 2000000
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def ones : X := fun _ => true
def piece (K : Kernel m) (d : Bool) (x : X) (h : Hbits m) (a : R) : ℝ :=
  if d = true ∧ a = 0 then (if x a then 1 else 0) else K a x h (x a)
def law (K : Kernel m) (d : Bool) (x : X) : ℝ :=
  ∑ h : Hbits m, (∏ a, piece K d x h a) * (1/2 : ℝ)^m

theorem law_pos {K : Kernel m} {s : Fin m → Fin n} (fit : Fits G r s K) (x : X) :
    0 < law K false x := by
  refine sum_pos (fun h _ => mul_pos (prod_pos ?_) (pow_pos (by norm_num) _)) univ_nonempty
  intro i _
  simpa [piece] using fit.pos i x h (x i)

namespace Layout
variable (l : Layout G r m) {K : Kernel m}
def refState := l.put (ones, default)
def weight (K : Kernel m) (d : Bool) (z : l.State) (i : Fin n) : ℝ :=
  if d = true ∧ i = r 0 then (if z i = l.refState i then 1 else 0)
  else l.raw K i z (z i)
def mass (K : Kernel m) (d : Bool) (z : l.State) := ∏ i, l.weight K d z i

theorem support (acy : Acyclic G) (fit : Fits G r l.src K) (d : Bool) (z : l.State)
    (hn : l.mass K d z ≠ 0) : z ∈ Set.range l.put := by
  obtain ⟨rank,h⟩ := acy
  let p : Pair m := (l.readX z, l.readH z)
  refine ⟨p, funext ?_⟩
  suffices hmain : ∀ k : ℕ, ∀ i, rank i < k → l.put p i = z i from
    fun i => hmain _ i (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    rcases classify (r := r) i with hh|⟨a,rfl⟩
    · have hw : l.weight K d z i ≠ 0 := fun e => hn (prod_eq_zero (mem_univ i) e)
      have hne : i ≠ r 0 := fun e => hh ⟨0,e.symm⟩
      have eq : l.raw K i z = l.row K i p :=
        (l.raw_loc K i z (l.put p) fun j hj => (ih j (by have := h i j hj; omega)).symm).trans
          (l.raw_put fit i p)
      simp only [weight,hne,and_false,ite_false,eq,l.row_hid _ _ hh] at hw
      rw [l.put_hid _ hh]
      apply (l.hid i hh).injective
      rw [Equiv.apply_symm_apply]
      funext w
      by_cases he : origin r l.src w = i
      · cases w with
        | inl a => exact (hh ⟨a,he⟩).elim
        | inr j =>
          change l.src j = i at he
          subst i
          simp [pkt,origin,bit,p,readH]
      · by_contra hbad
        exact hw (prod_eq_zero (mem_univ w) (by simp [coin,he,Ne.symm hbad]))
    · simp [put_obs,p,readX]

theorem weight_obs (fit : Fits G r l.src K) (p : Pair m) (d : Bool) (a : R) :
    l.weight K d (l.put p) (r a) = piece K d p.1 p.2 a := by
  unfold weight piece
  rw [l.raw_put fit, l.row_obs, refState, put_obs,put_obs]
  simp [l.inj.eq_iff,ones]

theorem weight_hid (fit : Fits G r l.src K) (p : Pair m) (d : Bool)
    (i : Fin n) (hi : Hidden r i) :
    l.weight K d (l.put p) i = ∏ k, if i = l.src k then (1/2 : ℝ) else 1 := by
  have ne (a) : i ≠ r a := fun h => hi ⟨a,h.symm⟩
  simp only [weight, ne,and_false,ite_false, l.raw_put fit, l.row_hid _ _ hi,
    l.put_hid _ hi, Equiv.apply_symm_apply, coin, ite_true]
  rw [Fintype.prod_sum_type]
  simp [origin,fun a => (ne a).symm,eq_comm]

theorem mass_put (fit : Fits G r l.src K) (p : Pair m) (d : Bool) :
    l.mass K d (l.put p) = (∏ a, piece K d p.1 p.2 a) * (1/2 : ℝ)^m := by
  let S := univ.image r
  unfold mass
  rw [← prod_mul_prod_compl S]
  congr 1
  · rw [prod_image l.inj.injOn]
    exact prod_congr rfl fun a _ => l.weight_obs fit p d a
  · have hh (i) : i ∈ Sᶜ ↔ Hidden r i := by simp [S,Hidden]
    rw [prod_congr rfl (fun i hi => l.weight_hid fit p d i ((hh i).mp hi)), prod_comm]
    have H (k) : l.src k ∈ Sᶜ := (hh _).mpr (l.sh k)
    simp [H]

theorem margin (acy : Acyclic G) (fit : Fits G r l.src K) (d : Bool) (S : Finset R)
    (z : l.State) : marg (l.mass K d) (S.image r) z = marg (law K d) S (l.readX z) := by
  unfold marg
  rw [sum_filter, sum_filter]
  symm
  let f := fun p : Pair m => if ∀ a ∈ S, p.1 a = l.readX z a then
    (∏ a, piece K d p.1 p.2 a) * (1/2 : ℝ)^m else 0
  calc
    _ = ∑ p : Pair m, f p := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ => ?_
      by_cases h : ∀ a ∈ S, x a = l.readX z a <;> simp [law,f,h]
    _ = _ := by
      refine Fintype.sum_of_injective l.put l.put_inj _ _ ?_ ?_
      · intro w hw
        have e := not_ne_iff.mp (mt (l.support acy fit d w) hw)
        simp [e]
      · intro p
        have he : (∀ i ∈ S.image r, l.put p i = z i) ↔ ∀ a ∈ S, p.1 a = l.readX z a := by
          simp only [forall_mem_image,readX,l.put_obs,Equiv.symm_apply_eq]
        simp only [f,he,l.mass_put fit]
end Layout
end

section
/- Right limits for scalar table entries. We only need finite sums, products
   and quotients whose limiting denominator is nonzero. -/
def AtZero (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ u, 0 < u → u < δ → |f u - a| < ε

namespace AtZero
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : AtZero (fun _ => a) a :=
  fun _ he => ⟨1,zero_lt_one,fun _ _ _ => by simpa using he⟩

theorem common (hf : AtZero f a) (hg : AtZero g b) {e d : ℝ} (he : 0 < e) (hd : 0 < d) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u, 0 < u → u < δ → |f u - a| < e ∧ |g u - b| < d := by
  obtain ⟨m,hm,p⟩ := hf e he
  obtain ⟨n,hn,q⟩ := hg d hd
  exact ⟨min m n,lt_min hm hn,fun u hu h => ⟨p u hu (lt_min_iff.mp h).1,q u hu (lt_min_iff.mp h).2⟩⟩

theorem add (hf : AtZero f a) (hg : AtZero g b) : AtZero (fun u => f u + g u) (a+b) := by
  intro ε he
  obtain ⟨δ,hδ,p⟩ := hf.common hg (half_pos he) (half_pos he)
  refine ⟨δ,hδ,fun u hu h => ?_⟩
  obtain ⟨p,q⟩ := p u hu h
  rw [show f u + g u - (a+b) = (f u-a)+(g u-b) by ring]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)

theorem mul (hf : AtZero f a) (hg : AtZero g b) : AtZero (fun u => f u * g u) (a*b) := by
  intro ε he
  have ha := add_pos_of_nonneg_of_pos (abs_nonneg a) zero_lt_one
  have hb := add_pos_of_nonneg_of_pos (abs_nonneg b) zero_lt_one
  obtain ⟨δ,hδ,p⟩ := hf.common hg (div_pos (half_pos he) hb)
    (lt_min (div_pos (half_pos he) ha) zero_lt_one)
  refine ⟨δ,hδ,fun u hu h => ?_⟩
  obtain ⟨p,q⟩ := p u hu h
  obtain ⟨q,t⟩ := lt_min_iff.mp q
  have ub : |g u| ≤ |b| + 1 := by linarith [abs_sub_abs_le_abs_sub (g u) b]
  have p' := (mul_le_mul_of_nonneg_left ub (abs_nonneg (f u-a))).trans_lt
    ((lt_div_iff₀ hb).mp p)
  have q' := (mul_le_mul_of_nonneg_left (lt_add_one |a|).le (abs_nonneg (g u-b))).trans_lt
    ((lt_div_iff₀ ha).mp q)
  rw [show f u * g u - a*b = (f u-a)*g u + (g u-b)*a by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  linarith

theorem inv (hf : AtZero f a) (ha : a ≠ 0) : AtZero (fun u => (f u)⁻¹) a⁻¹ := by
  intro ε he
  have hp := abs_pos.mpr ha
  obtain ⟨δ,hδ,p⟩ := hf _ (lt_min (half_pos hp) (mul_pos he (mul_pos (half_pos hp) hp)))
  refine ⟨δ,hδ,fun u hu h => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp (p u hu h)
  have ub : |a|/2 < |f u| := by
    rw [abs_sub_comm] at p
    linarith [abs_sub_abs_le_abs_sub a (f u)]
  have t := (half_pos hp).trans ub
  rw [inv_sub_inv (abs_pos.mp t) ha, abs_div,abs_mul,abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos t hp)).mpr
    (q.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right ub hp) he))

theorem div (hf : AtZero f a) (hg : AtZero g b) (hb : b ≠ 0) :
    AtZero (fun u => f u / g u) (a/b) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

theorem mix (a b : ℝ) : AtZero (fun u => (1-u)*a + u / b) a := by
  intro ε he
  have hc := add_pos_of_nonneg_of_pos (abs_nonneg (b⁻¹-a)) zero_lt_one
  refine ⟨_,div_pos he hc,fun u hu h => ?_⟩
  rw [show (1-u)*a + u/b - a = u*(b⁻¹-a) by rw [div_eq_mul_inv]; ring,
    abs_mul,abs_of_pos hu]
  exact (mul_lt_mul_of_pos_left (lt_add_one _) hu).trans ((lt_div_iff₀ hc).mp h)

theorem sum {ι : Type} {v : ι → ℝ → ℝ} {w : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, AtZero (v i) (w i)) :
    AtZero (fun u => ∑ i ∈ s, v i u) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod {ι : Type} {v : ι → ℝ → ℝ} {w : ι → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, AtZero (v i) (w i)) :
    AtZero (fun u => ∏ i ∈ s, v i u) (∏ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem unique (hf : AtZero f a) (hg : AtZero g b)
    (eq : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u = g u) : a = b := by
  by_contra ne
  have he := half_pos (abs_sub_pos.mpr ne)
  obtain ⟨δ,hδ,p⟩ := hf.common hg he he
  let u := min δ 1 / 2
  have hu : 0 < u := half_pos (lt_min hδ zero_lt_one)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (half_lt_self (lt_min hδ zero_lt_one))
  obtain ⟨p,q⟩ := p u hu h1
  rw [abs_sub_comm,eq u ⟨hu,h2⟩] at p
  linarith [abs_sub_le a (g u) b]
end AtZero
end

/- Mix every row with a uniform row. Validity applies for every mixing
weight strictly between zero and one. The observational law on the
roles has full support at the limit, so every division in the formula
has a positive limiting denominator. The sum case uses sum_read to
handle rebinding of roles. -/
noncomputable section
set_option maxHeartbeats 2000000
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
namespace Layout
variable (l : Layout G r m) {K : Kernel m}

def blend (K : Kernel m) (u : ℝ) (i : Fin n) (z : l.State) (v : l.V i) :=
  (1-u)*l.raw K i z v + u / (Fintype.card (l.V i) : ℝ)

def positive (fit : Fits G r l.src K) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    Model G l.V where
  cpt := l.blend K u
  local_ i z z' e := by funext v; unfold blend; rw [l.raw_loc _ i z z' e]
  pos i z v := by
    have : Nonempty (l.V i) := ⟨v⟩
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hu.2.le) (l.row_nn fit _ _ _))
      (div_pos hu.1 (Nat.cast_pos.mpr Fintype.card_pos))
  norm i z := by
    have : Nonempty (l.V i) := ⟨z i⟩
    have hc : (Fintype.card (l.V i) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [blend,raw,sum_add_distrib,← mul_sum,l.row_norm fit,sum_const,card_univ,
      nsmul_eq_mul, mul_one,mul_div_cancel₀ _ hc,sub_add_cancel]

def pert (K : Kernel m) (d : Bool) (u : ℝ) (z : l.State) : ℝ :=
  ∏ i, if d = true ∧ i = r 0 then (if z i = l.refState i then 1 else 0)
    else l.blend K u i z (z i)

theorem pert_false (fit : Fits G r l.src K) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    l.pert K false u = (l.positive fit u hu).joint := by
  funext z
  simp [pert,Model.joint,positive]

theorem pert_true (fit : Fits G r l.src K) (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    l.pert K true u = (l.positive fit u hu).doJoint {r 0} l.refState := by
  funext z
  unfold pert
  rw [← prod_erase_mul _ _ (mem_univ (r 0))]
  have h : (∏ i ∈ univ.erase (r 0), if true = true ∧ i = r 0 then
        (if z i = l.refState i then (1 : ℝ) else 0) else l.blend K u i z (z i)) =
        ∏ i ∈ univ.erase (r 0), l.blend K u i z (z i) := by
    exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]
  rw [h]
  by_cases e : z (r 0) = l.refState (r 0) <;> simp [Model.doJoint,positive,e,sdiff_singleton_eq_erase]

theorem limit_marg (acy : Acyclic G) (fit : Fits G r l.src K) (d : Bool) (S : Finset R)
    (z : l.State) : AtZero (fun u => marg (l.pert K d u) (S.image r) z)
      (marg (law K d) S (l.readX z)) := by
  rw [← l.margin acy fit]
  unfold marg
  refine AtZero.sum _ (fun w _ => ?_)
  unfold pert mass weight
  refine AtZero.prod _ (fun i _ => ?_)
  by_cases e : d = true ∧ i = r 0
  · simp only [ite_eq_left e]
    exact AtZero.const _
  · simp only [ite_eq_right e, blend]
    exact AtZero.mix _ _

theorem sum_read (S : Finset R) (z : l.State) (f : X → ℝ) :
    ∑ w ∈ off (S.image r) z, f (l.readX w) = ∑ x ∈ off S (l.readX z), f x := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert a S ha ih =>
    have hn : r a ∉ S.image r := by simpa [l.inj.eq_iff] using ha
    rw [image_insert, sum_off_insert hn, sum_off_insert ha, ← ih]
    refine sum_congr rfl fun w _ => ?_
    refine Fintype.sum_equiv (l.obs a) _ _ fun v => congrArg f ?_
    funext b
    by_cases e : b = a
    · subst b; simp [readX]
    · simp [readX,e,l.inj.ne e]

theorem limit_eval (acy : Acyclic G) (fit : Fits G r l.src K) (P : Formula R)
    (z : l.State) : AtZero (fun u => (P.map r).eval (l.pert K false u) z)
      (P.eval (law K false) (l.readX z)) ∧
      0 < P.eval (law K false) (l.readX z) := by
  induction P generalizing z with
  | prob a S =>
    have hp (S) : 0 < marg (law K false) S (l.readX z) :=
      marg_pos (fun x => (law_pos fit x).le) S (law_pos fit _)
    simp only [Formula.map,Formula.eval_prob,cond]
    constructor
    · have e := (l.limit_marg acy fit false ({a} ∪ S) z).div
        (l.limit_marg acy fit false S z) (hp S).ne'
      simpa only [image_union,image_singleton] using e
    · exact div_pos (hp _) (hp _)
  | mul A B ha hb =>
    exact ⟨(ha z).1.mul (hb z).1, mul_pos (ha z).2 (hb z).2⟩
  | div A B ha hb =>
    exact ⟨(ha z).1.div (hb z).1 (hb z).2.ne', div_pos (ha z).2 (hb z).2⟩
  | sum S A ih =>
    change AtZero (fun u => ∑ w ∈ off (S.image r) z, (A.map r).eval (l.pert K false u) w)
      (∑ x ∈ off S (l.readX z), A.eval (law K false) x) ∧
        0 < ∑ x ∈ off S (l.readX z), A.eval (law K false) x
    rw [← l.sum_read S z]
    exact ⟨AtZero.sum _ (fun w _ => (ih w).1),
      sum_pos (fun w _ => (ih w).2) ⟨z,by simp [off]⟩⟩

theorem transfer (acy : Acyclic G) (fit : Fits G r l.src K)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    F.eval (law K false) ones = marg (law K true) {1} ones := by
  have h := (l.limit_eval acy fit F l.refState).1
  have g := l.limit_marg acy fit true {1} l.refState
  have e : l.readX l.refState = ones := l.read_put _
  rw [e] at h g
  apply AtZero.unique h g
  intro u hu
  rw [l.pert_true fit u hu, l.pert_false fit u hu,image_singleton]
  exact hv l.card (l.positive fit u hu) l.refState
end Layout
end

/- A plan lists the input coordinates of each of the four binary tables.
With k true inputs the false entry has probability 1 / 2^(k+1).
The following reduction allows exact rational comparisons at the
all-true assignment to refute validity on the original DAG. -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

abbrev Plan (m : ℕ) := R → List (Wire m)

def chance (k : ℕ) (b : Bool) : ℚ :=
  if b then 1 - 1/(2:ℚ)^(k+1) else 1/(2:ℚ)^(k+1)

def tab (P : Plan m) (a : R) (x : X) (h : Hbits m) (v : Bool) : ℚ :=
  chance ((P a).countP (bit x h)) v

noncomputable def table (P : Plan m) : Kernel m := fun a x h v => tab P a x h v

def rationalLaw (P : Plan m) (d : Bool) (x : X) : ℚ :=
  ∑ h : Hbits m, (∏ a : R, if d = true ∧ a = 0 then
    (if x a then 1 else 0) else tab P a x h (x a)) * (1/2 : ℚ)^m

def Fails (P : Plan m) : Prop :=
  F.eval (rationalLaw P false) ones ≠ marg (rationalLaw P true) {1} ones

instance (P : Plan m) : Decidable (Fails P) := by unfold Fails; infer_instance

theorem fits_table (P : Plan m) (s : Fin m → Fin n)
    (w : ∀ a, ∀ j ∈ P a, Link G r (origin r s j) (r a)) :
    Fits G r s (table P) where
  loc a x h x' h' f := by
    funext v
    unfold table tab
    rw [List.countP_congr (l := P a) (p := bit x h) (q := bit x' h')
      (fun j hj => by rw [f j (w a j hj)])]
  pos a x h b := by
    unfold table tab chance
    apply Rat.cast_pos.mpr
    split
    · rw [sub_pos,one_div]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _))
    · exact div_pos zero_lt_one (pow_pos (by norm_num) _)
  norm a x h := by
    simp [table,tab,chance]

theorem cast_law (P : Plan m) (d : Bool) :
    law (table P) d = fun x => (rationalLaw P d x : ℝ) := by
  funext x
  unfold law rationalLaw
  rw [Rat.cast_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [Rat.cast_mul,Rat.cast_prod]
  rw [show (((1/2 : ℚ)^m : ℚ) : ℝ) = ((1/2 : ℚ) : ℝ)^m from map_pow (Rat.castHom ℝ) _ _]
  simp [piece,table,apply_ite]

theorem reject (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (P : Plan m)
    (fail : Fails P) (s : Fin m → Fin n) (hs : ∀ k, Hidden r (s k))
    (w : ∀ a, ∀ j ∈ P a, Link G r (origin r s j) (r a)) : False := by
  obtain ⟨l,he⟩ := layoutExists G hr s hs
  have hfit : Fits G r l.src (table P) := by rw [he]; exact fits_table P s w
  have e := l.transfer acy hfit hv
  rw [cast_law,cast_law, Formula.eval_cast, marg_cast] at e
  exact fail (by exact_mod_cast e)

theorem four {p : R → Prop} (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) :
    ∀ i, p i := by
  simp only [R, Fin.forall_fin_succ]
  exact ⟨h0,h1,h2,h3,fun i => Fin.elim0 i⟩

theorem feed {p : Wire m → Prop} {w : Wire m} {l : List (Wire m)}
    (h : p w) (t : ∀ j ∈ l, p j) : ∀ j ∈ w :: l, p j := by
  simpa only [List.forall_mem_cons] using And.intro h t

theorem emptyFeed {p : Wire m → Prop} : ∀ j ∈ ([] : List (Wire m)), p j := by simp
end

/- Helpers for checking the closure and disjointness of cuts. -/
section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem side {U Z L : Finset R} (B : Finset R)
    (cv : ∀ i : R, i ∈ L ∨ i ∈ Z ∨ i ∈ U ∨ i ∈ B)
    (hh : ∀ a ∈ L, ∀ b ∈ B, ¬Arrow G r b a) : ClosedSide G r U Z L :=
  fun a ha b h1 h2 h3 => hh a ha b ((((cv b).resolve_left h1).resolve_left h2).resolve_left h3)

theorem eachInsert {p : R → Prop} {a : R} {S : Finset R}
    (h : p a) (t : ∀ b ∈ S, p b) : ∀ b ∈ insert a S, p b :=
  (forall_mem_insert a S p).mpr ⟨h,t⟩
theorem eachLast {p : R → Prop} {a : R}
    (h : p a) : ∀ b ∈ ({a} : Finset R), p b := by simpa using h
theorem eachNone {p : R → Prop} : ∀ b ∈ (∅ : Finset R), p b := by simp
theorem nrev {i j : R} (h : ¬Fork G r i j) : ¬Fork G r j i := fun t => h t.rev

end

/- Local obstructions. Each proof requires only the indicated paths.
The arithmetic checks evaluate the two rational expressions on bits.
All other edges of the original DAG may be present. -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def spec0 : Plan 1 := ![[.inr 0], [.inr 0], [], []]
theorem mismatch0 : Fails spec0 := by decide +kernel
theorem obstruction0 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hTY : Fork G r 0 1) : False := by
  obtain ⟨sTY,uTY,pTYT,pTYY⟩ := hTY
  refine reject acy hr hv spec0 mismatch0 ![sTY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uTY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pTYT emptyFeed)
    · exact (feed pTYY emptyFeed)
    · exact emptyFeed
    · exact emptyFeed

def spec1 : Plan 0 := ![[.inl 1], [], [], []]
theorem mismatch1 : Fails spec1 := by decide +kernel
theorem obstruction1 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyt : Arrow G r 1 0) : False := by
  refine reject acy hr hv spec1 mismatch1 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hyt emptyFeed)
    · exact emptyFeed
    · exact emptyFeed
    · exact emptyFeed

def spec2 : Plan 2 := ![[.inr 0], [.inr 1], [.inr 0, .inr 1], []]
theorem mismatch2 : Fails spec2 := by decide +kernel
theorem obstruction2 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hAY : Fork G r 2 1) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec2 mismatch2 ![sAT, sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pATA (feed pAYA emptyFeed))
    · exact emptyFeed

def spec3 : Plan 1 := ![[.inr 0], [], [.inr 0, .inl 1], []]
theorem mismatch3 : Fails spec3 := by decide +kernel
theorem obstruction3 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec3 mismatch3 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact emptyFeed
    · exact (feed pATA (feed hya emptyFeed))
    · exact emptyFeed

def spec4 : Plan 1 := ![[], [.inr 0], [.inr 0, .inl 0], []]
theorem mismatch4 : Fails spec4 := by decide +kernel
theorem obstruction4 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hta : Arrow G r 0 2) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec4 mismatch4 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA (feed hta emptyFeed))
    · exact emptyFeed

def spec5 : Plan 1 := ![[.inr 0], [.inl 3], [], [.inr 0]]
theorem mismatch5 : Fails spec5 := by decide +kernel
theorem obstruction5 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hby : Arrow G r 3 1) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec5 mismatch5 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed hby emptyFeed)
    · exact emptyFeed
    · exact (feed pBTB emptyFeed)

def spec6 : Plan 1 := ![[.inl 3], [.inr 0], [], [.inr 0]]
theorem mismatch6 : Fails spec6 := by decide +kernel
theorem obstruction6 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hbt : Arrow G r 3 0) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec6 mismatch6 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hbt emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBYB emptyFeed)

def spec7 : Plan 0 := ![[], [.inl 2], [.inl 0], []]
theorem mismatch7 : Fails spec7 := by decide +kernel
theorem obstruction7 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : Arrow G r 2 1) (hta : Arrow G r 0 2) : False := by
  refine reject acy hr hv spec7 mismatch7 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hay emptyFeed)
    · exact (feed hta emptyFeed)
    · exact emptyFeed

def spec8 : Plan 0 := ![[.inl 3], [.inl 3], [], []]
theorem mismatch8 : Fails spec8 := by decide +kernel
theorem obstruction8 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : Arrow G r 3 0) (hby : Arrow G r 3 1) : False := by
  refine reject acy hr hv spec8 mismatch8 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hbt emptyFeed)
    · exact (feed hby emptyFeed)
    · exact emptyFeed
    · exact emptyFeed

def spec9 : Plan 0 := ![[.inl 3], [], [], [.inl 1]]
theorem mismatch9 : Fails spec9 := by decide +kernel
theorem obstruction9 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : Arrow G r 3 0) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec9 mismatch9 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hbt emptyFeed)
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hyb emptyFeed)

def spec10 : Plan 0 := ![[], [], [.inl 0, .inl 1], []]
theorem mismatch10 : Fails spec10 := by decide +kernel
theorem obstruction10 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : Arrow G r 0 2) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec10 mismatch10 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hta (feed hya emptyFeed))
    · exact emptyFeed

def spec11 : Plan 0 := ![[], [.inl 0], [.inl 1], []]
theorem mismatch11 : Fails spec11 := by decide +kernel
theorem obstruction11 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hty : Arrow G r 0 1) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec11 mismatch11 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hty emptyFeed)
    · exact (feed hya emptyFeed)
    · exact emptyFeed

def spec12 : Plan 3 := ![[.inr 1], [.inr 2], [.inr 0, .inr 1], [.inr 0, .inr 2]]
theorem mismatch12 : Fails spec12 := by decide +kernel
theorem obstruction12 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAT : Fork G r 2 0) (hBY : Fork G r 3 1) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec12 mismatch12 ![sAB, sAT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed pABA (feed pATA emptyFeed))
    · exact (feed pABB (feed pBYB emptyFeed))

def spec13 : Plan 2 := ![[.inr 1], [], [.inr 0, .inr 1], [.inr 0, .inl 1]]
theorem mismatch13 : Fails spec13 := by decide +kernel
theorem obstruction13 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAT : Fork G r 2 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec13 mismatch13 ![sAB, sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact emptyFeed
    · exact (feed pABA (feed pATA emptyFeed))
    · exact (feed pABB (feed hyb emptyFeed))

def spec14 : Plan 3 := ![[.inr 2], [.inr 1], [.inr 0, .inr 1], [.inr 0, .inr 2]]
theorem mismatch14 : Fails spec14 := by decide +kernel
theorem obstruction14 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAY : Fork G r 2 1) (hBT : Fork G r 3 0) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec14 mismatch14 ![sAB, sAY, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAY,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pABA (feed pAYA emptyFeed))
    · exact (feed pABB (feed pBTB emptyFeed))

def spec15 : Plan 2 := ![[.inl 2], [.inr 1], [.inr 0, .inr 1], [.inr 0]]
theorem mismatch15 : Fails spec15 := by decide +kernel
theorem obstruction15 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAY : Fork G r 2 1) (hat : Arrow G r 2 0) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec15 mismatch15 ![sAB, sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pABA (feed pAYA emptyFeed))
    · exact (feed pABB emptyFeed)

def spec16 : Plan 2 := ![[.inl 3], [.inr 1], [.inr 0, .inr 1], [.inr 0]]
theorem mismatch16 : Fails spec16 := by decide +kernel
theorem obstruction16 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAY : Fork G r 2 1) (hbt : Arrow G r 3 0) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec16 mismatch16 ![sAB, sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hbt emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pABA (feed pAYA emptyFeed))
    · exact (feed pABB emptyFeed)

def spec17 : Plan 2 := ![[], [.inr 1], [.inr 0, .inr 1], [.inr 0, .inl 0]]
theorem mismatch17 : Fails spec17 := by decide +kernel
theorem obstruction17 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hAY : Fork G r 2 1) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec17 mismatch17 ![sAB, sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pAYY emptyFeed)
    · exact (feed pABA (feed pAYA emptyFeed))
    · exact (feed pABB (feed htb emptyFeed))

def spec18 : Plan 3 := ![[.inr 1], [.inr 2], [.inr 0], [.inr 0, .inr 1, .inr 2]]
theorem mismatch18 : Fails spec18 := by decide +kernel
theorem obstruction18 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec18 mismatch18 ![sAB, sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed pBTB (feed pBYB emptyFeed)))

def spec19 : Plan 2 := ![[.inr 1], [], [.inr 0, .inl 1], [.inr 0, .inr 1]]
theorem mismatch19 : Fails spec19 := by decide +kernel
theorem obstruction19 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBT : Fork G r 3 0) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec19 mismatch19 ![sAB, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed pABA (feed hya emptyFeed))
    · exact (feed pABB (feed pBTB emptyFeed))

def spec20 : Plan 2 := ![[.inr 1], [], [.inr 0], [.inr 0, .inr 1, .inl 1]]
theorem mismatch20 : Fails spec20 := by decide +kernel
theorem obstruction20 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBT : Fork G r 3 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec20 mismatch20 ![sAB, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed pBTB (feed hyb emptyFeed)))

def spec21 : Plan 2 := ![[.inl 2], [.inr 1], [.inr 0], [.inr 0, .inr 1]]
theorem mismatch21 : Fails spec21 := by decide +kernel
theorem obstruction21 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBY : Fork G r 3 1) (hat : Arrow G r 2 0) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec21 mismatch21 ![sAB, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed pBYB emptyFeed))

def spec22 : Plan 2 := ![[], [.inr 1], [.inr 0, .inl 0], [.inr 0, .inr 1]]
theorem mismatch22 : Fails spec22 := by decide +kernel
theorem obstruction22 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBY : Fork G r 3 1) (hta : Arrow G r 0 2) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec22 mismatch22 ![sAB, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed pABA (feed hta emptyFeed))
    · exact (feed pABB (feed pBYB emptyFeed))

def spec23 : Plan 2 := ![[], [.inr 1], [.inr 0], [.inr 0, .inr 1, .inl 0]]
theorem mismatch23 : Fails spec23 := by decide +kernel
theorem obstruction23 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hBY : Fork G r 3 1) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec23 mismatch23 ![sAB, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed pBYB (feed htb emptyFeed)))

def spec24 : Plan 1 := ![[.inl 2], [.inl 3], [.inr 0], [.inr 0]]
theorem mismatch24 : Fails spec24 := by decide +kernel
theorem obstruction24 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hat : Arrow G r 2 0) (hby : Arrow G r 3 1) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec24 mismatch24 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hby emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB emptyFeed)

def spec25 : Plan 1 := ![[.inl 2], [], [.inr 0, .inl 1], [.inr 0]]
theorem mismatch25 : Fails spec25 := by decide +kernel
theorem obstruction25 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hat : Arrow G r 2 0) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec25 mismatch25 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact (feed pABA (feed hya emptyFeed))
    · exact (feed pABB emptyFeed)

def spec26 : Plan 1 := ![[.inl 2], [], [.inr 0], [.inr 0, .inl 1]]
theorem mismatch26 : Fails spec26 := by decide +kernel
theorem obstruction26 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hat : Arrow G r 2 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec26 mismatch26 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed hyb emptyFeed))

def spec27 : Plan 1 := ![[.inl 3], [], [.inr 0, .inl 1], [.inr 0]]
theorem mismatch27 : Fails spec27 := by decide +kernel
theorem obstruction27 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hbt : Arrow G r 3 0) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec27 mismatch27 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hbt emptyFeed)
    · exact emptyFeed
    · exact (feed pABA (feed hya emptyFeed))
    · exact (feed pABB emptyFeed)

def spec28 : Plan 1 := ![[], [.inl 3], [.inr 0], [.inr 0, .inl 0]]
theorem mismatch28 : Fails spec28 := by decide +kernel
theorem obstruction28 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec28 mismatch28 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed htb emptyFeed))

def spec29 : Plan 1 := ![[], [], [.inr 0, .inl 0], [.inr 0, .inl 1]]
theorem mismatch29 : Fails spec29 := by decide +kernel
theorem obstruction29 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hta : Arrow G r 0 2) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec29 mismatch29 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed pABA (feed hta emptyFeed))
    · exact (feed pABB (feed hyb emptyFeed))

def spec30 : Plan 1 := ![[], [], [.inr 0, .inl 1], [.inr 0, .inl 0]]
theorem mismatch30 : Fails spec30 := by decide +kernel
theorem obstruction30 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (htb : Arrow G r 0 3) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec30 mismatch30 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed pABA (feed hya emptyFeed))
    · exact (feed pABB (feed htb emptyFeed))

def spec31 : Plan 1 := ![[], [], [.inr 0], [.inr 0, .inl 0, .inl 1]]
theorem mismatch31 : Fails spec31 := by decide +kernel
theorem obstruction31 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec31 mismatch31 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed htb (feed hyb emptyFeed)))

def spec32 : Plan 1 := ![[], [.inl 0], [.inr 0], [.inr 0, .inl 1]]
theorem mismatch32 : Fails spec32 := by decide +kernel
theorem obstruction32 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAB : Fork G r 2 3) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAB,uAB,pABA,pABB⟩ := hAB
  refine reject acy hr hv spec32 mismatch32 ![sAB] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAB,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed hty emptyFeed)
    · exact (feed pABA emptyFeed)
    · exact (feed pABB (feed hyb emptyFeed))

def spec33 : Plan 3 := ![[.inr 0, .inr 1], [.inr 2], [.inr 0], [.inr 1, .inr 2]]
theorem mismatch33 : Fails spec33 := by decide +kernel
theorem obstruction33 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec33 mismatch33 ![sAT, sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT (feed pBTT emptyFeed))
    · exact (feed pBYY emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed pBTB (feed pBYB emptyFeed))

def spec34 : Plan 2 := ![[.inr 0, .inr 1], [], [.inr 0], [.inr 1, .inl 1]]
theorem mismatch34 : Fails spec34 := by decide +kernel
theorem obstruction34 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hBT : Fork G r 3 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec34 mismatch34 ![sAT, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT (feed pBTT emptyFeed))
    · exact emptyFeed
    · exact (feed pATA emptyFeed)
    · exact (feed pBTB (feed hyb emptyFeed))

def spec35 : Plan 2 := ![[.inr 0], [.inr 1], [.inr 0], [.inr 1, .inl 2]]
theorem mismatch35 : Fails spec35 := by decide +kernel
theorem obstruction35 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hBY : Fork G r 3 1) (hab : Arrow G r 2 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec35 mismatch35 ![sAT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed pBYB (feed hab emptyFeed))

def spec36 : Plan 2 := ![[.inr 0], [.inr 1], [.inr 0], [.inr 1, .inl 0]]
theorem mismatch36 : Fails spec36 := by decide +kernel
theorem obstruction36 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hBY : Fork G r 3 1) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec36 mismatch36 ![sAT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed pBYB (feed htb emptyFeed))

def spec37 : Plan 1 := ![[.inr 0], [.inl 3], [.inr 0], [.inl 2]]
theorem mismatch37 : Fails spec37 := by decide +kernel
theorem obstruction37 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hab : Arrow G r 2 3) (hby : Arrow G r 3 1) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec37 mismatch37 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed hby emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed hab emptyFeed)

def spec38 : Plan 1 := ![[.inr 0], [], [.inr 0], [.inl 2, .inl 1]]
theorem mismatch38 : Fails spec38 := by decide +kernel
theorem obstruction38 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hab : Arrow G r 2 3) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec38 mismatch38 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact emptyFeed
    · exact (feed pATA emptyFeed)
    · exact (feed hab (feed hyb emptyFeed))

def spec39 : Plan 1 := ![[.inr 0], [.inl 2], [.inr 0], [.inl 1]]
theorem mismatch39 : Fails spec39 := by decide +kernel
theorem obstruction39 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hay : Arrow G r 2 1) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec39 mismatch39 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed hay emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed hyb emptyFeed)

def spec40 : Plan 1 := ![[.inr 0], [.inl 3], [.inr 0], [.inl 0]]
theorem mismatch40 : Fails spec40 := by decide +kernel
theorem obstruction40 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec40 mismatch40 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed hby emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed htb emptyFeed)

def spec41 : Plan 1 := ![[.inr 0], [], [.inr 0], [.inl 0, .inl 1]]
theorem mismatch41 : Fails spec41 := by decide +kernel
theorem obstruction41 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec41 mismatch41 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact emptyFeed
    · exact (feed pATA emptyFeed)
    · exact (feed htb (feed hyb emptyFeed))

def spec42 : Plan 1 := ![[.inr 0], [.inl 0], [.inr 0], [.inl 1]]
theorem mismatch42 : Fails spec42 := by decide +kernel
theorem obstruction42 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAT : Fork G r 2 0) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAT,uAT,pATA,pATT⟩ := hAT
  refine reject acy hr hv spec42 mismatch42 ![sAT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pATT emptyFeed)
    · exact (feed hty emptyFeed)
    · exact (feed pATA emptyFeed)
    · exact (feed hyb emptyFeed)

def spec43 : Plan 2 := ![[.inr 1], [.inr 0], [.inr 0, .inl 3], [.inr 1]]
theorem mismatch43 : Fails spec43 := by decide +kernel
theorem obstruction43 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hBT : Fork G r 3 0) (hba : Arrow G r 3 2) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec43 mismatch43 ![sAY, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA (feed hba emptyFeed))
    · exact (feed pBTB emptyFeed)

def spec44 : Plan 2 := ![[.inr 1], [.inr 0], [.inr 0], [.inr 1, .inl 1]]
theorem mismatch44 : Fails spec44 := by decide +kernel
theorem obstruction44 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hBT : Fork G r 3 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec44 mismatch44 ![sAY, sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA emptyFeed)
    · exact (feed pBTB (feed hyb emptyFeed))

def spec45 : Plan 1 := ![[.inl 2], [.inr 0], [.inr 0, .inl 3], []]
theorem mismatch45 : Fails spec45 := by decide +kernel
theorem obstruction45 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hat : Arrow G r 2 0) (hba : Arrow G r 3 2) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec45 mismatch45 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA (feed hba emptyFeed))
    · exact emptyFeed

def spec46 : Plan 1 := ![[.inl 2], [.inr 0], [.inr 0], [.inl 1]]
theorem mismatch46 : Fails spec46 := by decide +kernel
theorem obstruction46 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hat : Arrow G r 2 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec46 mismatch46 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA emptyFeed)
    · exact (feed hyb emptyFeed)

def spec47 : Plan 1 := ![[.inl 3], [.inr 0], [.inr 0, .inl 3], []]
theorem mismatch47 : Fails spec47 := by decide +kernel
theorem obstruction47 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hba : Arrow G r 3 2) (hbt : Arrow G r 3 0) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec47 mismatch47 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hbt emptyFeed)
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA (feed hba emptyFeed))
    · exact emptyFeed

def spec48 : Plan 1 := ![[], [.inr 0], [.inr 0, .inl 3], [.inl 0]]
theorem mismatch48 : Fails spec48 := by decide +kernel
theorem obstruction48 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hba : Arrow G r 3 2) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec48 mismatch48 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA (feed hba emptyFeed))
    · exact (feed htb emptyFeed)

def spec49 : Plan 1 := ![[], [.inr 0], [.inr 0], [.inl 0, .inl 1]]
theorem mismatch49 : Fails spec49 := by decide +kernel
theorem obstruction49 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec49 mismatch49 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pAYY emptyFeed)
    · exact (feed pAYA emptyFeed)
    · exact (feed htb (feed hyb emptyFeed))

def spec50 : Plan 1 := ![[], [.inr 0, .inl 0], [.inr 0], [.inl 1]]
theorem mismatch50 : Fails spec50 := by decide +kernel
theorem obstruction50 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hAY : Fork G r 2 1) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sAY,uAY,pAYA,pAYY⟩ := hAY
  refine reject acy hr hv spec50 mismatch50 ![sAY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uAY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pAYY (feed hty emptyFeed))
    · exact (feed pAYA emptyFeed)
    · exact (feed hyb emptyFeed)

def spec51 : Plan 2 := ![[.inr 0], [.inr 1], [], [.inr 0, .inr 1, .inl 2]]
theorem mismatch51 : Fails spec51 := by decide +kernel
theorem obstruction51 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) (hab : Arrow G r 2 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec51 mismatch51 ![sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBTB (feed pBYB (feed hab emptyFeed)))

def spec52 : Plan 2 := ![[.inr 0, .inl 2], [.inr 1], [], [.inr 0, .inr 1]]
theorem mismatch52 : Fails spec52 := by decide +kernel
theorem obstruction52 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) (hat : Arrow G r 2 0) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec52 mismatch52 ![sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT (feed hat emptyFeed))
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBTB (feed pBYB emptyFeed))

def spec53 : Plan 2 := ![[.inr 0], [.inr 1], [.inl 3], [.inr 0, .inr 1]]
theorem mismatch53 : Fails spec53 := by decide +kernel
theorem obstruction53 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) (hba : Arrow G r 3 2) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec53 mismatch53 ![sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed pBTB (feed pBYB emptyFeed))

def spec54 : Plan 2 := ![[.inr 0], [.inr 1], [.inl 0], [.inr 0, .inr 1]]
theorem mismatch54 : Fails spec54 := by decide +kernel
theorem obstruction54 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) (hta : Arrow G r 0 2) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec54 mismatch54 ![sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed pBTB (feed pBYB emptyFeed))

def spec55 : Plan 2 := ![[.inr 0], [.inr 1], [.inl 1], [.inr 0, .inr 1]]
theorem mismatch55 : Fails spec55 := by decide +kernel
theorem obstruction55 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hBY : Fork G r 3 1) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec55 mismatch55 ![sBT, sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed hya emptyFeed)
    · exact (feed pBTB (feed pBYB emptyFeed))

def spec56 : Plan 1 := ![[.inr 0], [], [], [.inr 0, .inl 2, .inl 1]]
theorem mismatch56 : Fails spec56 := by decide +kernel
theorem obstruction56 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hab : Arrow G r 2 3) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec56 mismatch56 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed pBTB (feed hab (feed hyb emptyFeed)))

def spec57 : Plan 1 := ![[.inr 0, .inl 2], [], [], [.inr 0, .inl 1]]
theorem mismatch57 : Fails spec57 := by decide +kernel
theorem obstruction57 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hat : Arrow G r 2 0) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec57 mismatch57 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT (feed hat emptyFeed))
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed pBTB (feed hyb emptyFeed))

def spec58 : Plan 1 := ![[.inr 0], [.inl 2], [], [.inr 0, .inl 1]]
theorem mismatch58 : Fails spec58 := by decide +kernel
theorem obstruction58 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hay : Arrow G r 2 1) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec58 mismatch58 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact (feed hay emptyFeed)
    · exact emptyFeed
    · exact (feed pBTB (feed hyb emptyFeed))

def spec59 : Plan 1 := ![[.inr 0], [], [.inl 3, .inl 1], [.inr 0]]
theorem mismatch59 : Fails spec59 := by decide +kernel
theorem obstruction59 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hba : Arrow G r 3 2) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec59 mismatch59 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed hba (feed hya emptyFeed))
    · exact (feed pBTB emptyFeed)

def spec60 : Plan 1 := ![[.inr 0], [], [.inl 3], [.inr 0, .inl 1]]
theorem mismatch60 : Fails spec60 := by decide +kernel
theorem obstruction60 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hba : Arrow G r 3 2) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec60 mismatch60 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed hba emptyFeed)
    · exact (feed pBTB (feed hyb emptyFeed))

def spec61 : Plan 1 := ![[.inr 0], [], [.inl 0], [.inr 0, .inl 1]]
theorem mismatch61 : Fails spec61 := by decide +kernel
theorem obstruction61 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hta : Arrow G r 0 2) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec61 mismatch61 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed hta emptyFeed)
    · exact (feed pBTB (feed hyb emptyFeed))

def spec62 : Plan 1 := ![[.inr 0], [], [.inl 1], [.inr 0, .inl 1]]
theorem mismatch62 : Fails spec62 := by decide +kernel
theorem obstruction62 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Fork G r 3 0) (hya : Arrow G r 1 2) (hyb : Arrow G r 1 3) : False := by
  obtain ⟨sBT,uBT,pBTB,pBTT⟩ := hBT
  refine reject acy hr hv spec62 mismatch62 ![sBT] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBT,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed pBTT emptyFeed)
    · exact emptyFeed
    · exact (feed hya emptyFeed)
    · exact (feed pBTB (feed hyb emptyFeed))

def spec63 : Plan 1 := ![[.inl 2], [.inr 0], [], [.inr 0, .inl 2]]
theorem mismatch63 : Fails spec63 := by decide +kernel
theorem obstruction63 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hab : Arrow G r 2 3) (hat : Arrow G r 2 0) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec63 mismatch63 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBYB (feed hab emptyFeed))

def spec64 : Plan 1 := ![[], [.inr 0], [.inl 0], [.inr 0, .inl 2]]
theorem mismatch64 : Fails spec64 := by decide +kernel
theorem obstruction64 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hab : Arrow G r 2 3) (hta : Arrow G r 0 2) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec64 mismatch64 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed pBYB (feed hab emptyFeed))

def spec65 : Plan 1 := ![[], [.inr 0], [], [.inr 0, .inl 2, .inl 0]]
theorem mismatch65 : Fails spec65 := by decide +kernel
theorem obstruction65 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hab : Arrow G r 2 3) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec65 mismatch65 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBYB (feed hab (feed htb emptyFeed)))

def spec66 : Plan 1 := ![[.inl 2], [.inr 0], [.inl 3], [.inr 0]]
theorem mismatch66 : Fails spec66 := by decide +kernel
theorem obstruction66 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hat : Arrow G r 2 0) (hba : Arrow G r 3 2) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec66 mismatch66 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed pBYB emptyFeed)

def spec67 : Plan 1 := ![[.inl 2], [.inr 0], [], [.inr 0, .inl 0]]
theorem mismatch67 : Fails spec67 := by decide +kernel
theorem obstruction67 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hat : Arrow G r 2 0) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec67 mismatch67 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact emptyFeed
    · exact (feed pBYB (feed htb emptyFeed))

def spec68 : Plan 1 := ![[.inl 2], [.inr 0], [.inl 1], [.inr 0]]
theorem mismatch68 : Fails spec68 := by decide +kernel
theorem obstruction68 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hat : Arrow G r 2 0) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec68 mismatch68 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed pBYY emptyFeed)
    · exact (feed hya emptyFeed)
    · exact (feed pBYB emptyFeed)

def spec69 : Plan 1 := ![[], [.inr 0], [.inl 3], [.inr 0, .inl 0]]
theorem mismatch69 : Fails spec69 := by decide +kernel
theorem obstruction69 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hba : Arrow G r 3 2) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec69 mismatch69 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed pBYB (feed htb emptyFeed))

def spec70 : Plan 1 := ![[], [.inr 0], [.inl 0], [.inr 0, .inl 0]]
theorem mismatch70 : Fails spec70 := by decide +kernel
theorem obstruction70 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (hta : Arrow G r 0 2) (htb : Arrow G r 0 3) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec70 mismatch70 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed pBYB (feed htb emptyFeed))

def spec71 : Plan 1 := ![[], [.inr 0], [.inl 1], [.inr 0, .inl 0]]
theorem mismatch71 : Fails spec71 := by decide +kernel
theorem obstruction71 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hBY : Fork G r 3 1) (htb : Arrow G r 0 3) (hya : Arrow G r 1 2) : False := by
  obtain ⟨sBY,uBY,pBYB,pBYY⟩ := hBY
  refine reject acy hr hv spec71 mismatch71 ![sBY] ?_ ?_
  · simp only [Fin.forall_fin_succ]
    exact ⟨uBY,fun i => Fin.elim0 i⟩
  · apply four
    · exact emptyFeed
    · exact (feed pBYY emptyFeed)
    · exact (feed hya emptyFeed)
    · exact (feed pBYB (feed htb emptyFeed))

def spec72 : Plan 0 := ![[.inl 2], [.inl 3], [], [.inl 2]]
theorem mismatch72 : Fails spec72 := by decide +kernel
theorem obstruction72 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hat : Arrow G r 2 0) (hby : Arrow G r 3 1) : False := by
  refine reject acy hr hv spec72 mismatch72 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hby emptyFeed)
    · exact emptyFeed
    · exact (feed hab emptyFeed)

def spec73 : Plan 0 := ![[.inl 2], [], [], [.inl 2, .inl 1]]
theorem mismatch73 : Fails spec73 := by decide +kernel
theorem obstruction73 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hat : Arrow G r 2 0) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec73 mismatch73 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hab (feed hyb emptyFeed))

def spec74 : Plan 0 := ![[], [.inl 3], [.inl 0], [.inl 2]]
theorem mismatch74 : Fails spec74 := by decide +kernel
theorem obstruction74 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hby : Arrow G r 3 1) (hta : Arrow G r 0 2) : False := by
  refine reject acy hr hv spec74 mismatch74 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed hab emptyFeed)

def spec75 : Plan 0 := ![[], [.inl 3], [], [.inl 2, .inl 0]]
theorem mismatch75 : Fails spec75 := by decide +kernel
theorem obstruction75 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) : False := by
  refine reject acy hr hv spec75 mismatch75 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact emptyFeed
    · exact (feed hab (feed htb emptyFeed))

def spec76 : Plan 0 := ![[], [], [.inl 0], [.inl 2, .inl 1]]
theorem mismatch76 : Fails spec76 := by decide +kernel
theorem obstruction76 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hta : Arrow G r 0 2) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec76 mismatch76 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hta emptyFeed)
    · exact (feed hab (feed hyb emptyFeed))

def spec77 : Plan 0 := ![[], [], [], [.inl 2, .inl 0, .inl 1]]
theorem mismatch77 : Fails spec77 := by decide +kernel
theorem obstruction77 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec77 mismatch77 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hab (feed htb (feed hyb emptyFeed)))

def spec78 : Plan 0 := ![[], [.inl 0], [], [.inl 2, .inl 1]]
theorem mismatch78 : Fails spec78 := by decide +kernel
theorem obstruction78 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : Arrow G r 2 3) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec78 mismatch78 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hty emptyFeed)
    · exact emptyFeed
    · exact (feed hab (feed hyb emptyFeed))

def spec79 : Plan 0 := ![[.inl 2], [.inl 2], [], [.inl 1]]
theorem mismatch79 : Fails spec79 := by decide +kernel
theorem obstruction79 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hay : Arrow G r 2 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec79 mismatch79 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hay emptyFeed)
    · exact emptyFeed
    · exact (feed hyb emptyFeed)

def spec80 : Plan 0 := ![[.inl 2], [.inl 3], [.inl 3], []]
theorem mismatch80 : Fails spec80 := by decide +kernel
theorem obstruction80 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hba : Arrow G r 3 2) (hby : Arrow G r 3 1) : False := by
  refine reject acy hr hv spec80 mismatch80 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hby emptyFeed)
    · exact (feed hba emptyFeed)
    · exact emptyFeed

def spec81 : Plan 0 := ![[.inl 2], [], [.inl 3, .inl 1], []]
theorem mismatch81 : Fails spec81 := by decide +kernel
theorem obstruction81 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hba : Arrow G r 3 2) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec81 mismatch81 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact (feed hba (feed hya emptyFeed))
    · exact emptyFeed

def spec82 : Plan 0 := ![[.inl 2], [], [.inl 3], [.inl 1]]
theorem mismatch82 : Fails spec82 := by decide +kernel
theorem obstruction82 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hba : Arrow G r 3 2) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec82 mismatch82 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact (feed hba emptyFeed)
    · exact (feed hyb emptyFeed)

def spec83 : Plan 0 := ![[.inl 2], [.inl 3], [], [.inl 0]]
theorem mismatch83 : Fails spec83 := by decide +kernel
theorem obstruction83 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) : False := by
  refine reject acy hr hv spec83 mismatch83 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hby emptyFeed)
    · exact emptyFeed
    · exact (feed htb emptyFeed)

def spec84 : Plan 0 := ![[.inl 2], [.inl 3], [.inl 1], []]
theorem mismatch84 : Fails spec84 := by decide +kernel
theorem obstruction84 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hby : Arrow G r 3 1) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec84 mismatch84 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hby emptyFeed)
    · exact (feed hya emptyFeed)
    · exact emptyFeed

def spec85 : Plan 0 := ![[.inl 2], [], [], [.inl 0, .inl 1]]
theorem mismatch85 : Fails spec85 := by decide +kernel
theorem obstruction85 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec85 mismatch85 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed htb (feed hyb emptyFeed))

def spec86 : Plan 0 := ![[.inl 2], [.inl 0], [], [.inl 1]]
theorem mismatch86 : Fails spec86 := by decide +kernel
theorem obstruction86 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec86 mismatch86 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact (feed hty emptyFeed)
    · exact emptyFeed
    · exact (feed hyb emptyFeed)

def spec87 : Plan 0 := ![[.inl 2], [], [.inl 1], [.inl 1]]
theorem mismatch87 : Fails spec87 := by decide +kernel
theorem obstruction87 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : Arrow G r 2 0) (hya : Arrow G r 1 2) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec87 mismatch87 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hat emptyFeed)
    · exact emptyFeed
    · exact (feed hya emptyFeed)
    · exact (feed hyb emptyFeed)

def spec88 : Plan 0 := ![[], [.inl 2], [.inl 3], [.inl 0]]
theorem mismatch88 : Fails spec88 := by decide +kernel
theorem obstruction88 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : Arrow G r 2 1) (hba : Arrow G r 3 2) (htb : Arrow G r 0 3) : False := by
  refine reject acy hr hv spec88 mismatch88 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hay emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed htb emptyFeed)

def spec89 : Plan 0 := ![[], [.inl 2], [], [.inl 0, .inl 1]]
theorem mismatch89 : Fails spec89 := by decide +kernel
theorem obstruction89 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : Arrow G r 2 1) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec89 mismatch89 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hay emptyFeed)
    · exact emptyFeed
    · exact (feed htb (feed hyb emptyFeed))

def spec90 : Plan 0 := ![[], [.inl 2, .inl 0], [], [.inl 1]]
theorem mismatch90 : Fails spec90 := by decide +kernel
theorem obstruction90 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : Arrow G r 2 1) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec90 mismatch90 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hay (feed hty emptyFeed))
    · exact emptyFeed
    · exact (feed hyb emptyFeed)

def spec91 : Plan 0 := ![[.inl 3], [], [.inl 3, .inl 1], []]
theorem mismatch91 : Fails spec91 := by decide +kernel
theorem obstruction91 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : Arrow G r 3 2) (hbt : Arrow G r 3 0) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec91 mismatch91 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact (feed hbt emptyFeed)
    · exact emptyFeed
    · exact (feed hba (feed hya emptyFeed))
    · exact emptyFeed

def spec92 : Plan 0 := ![[], [.inl 3], [.inl 3], [.inl 0]]
theorem mismatch92 : Fails spec92 := by decide +kernel
theorem obstruction92 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : Arrow G r 3 2) (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) : False := by
  refine reject acy hr hv spec92 mismatch92 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed htb emptyFeed)

def spec93 : Plan 0 := ![[], [], [.inl 3, .inl 1], [.inl 0]]
theorem mismatch93 : Fails spec93 := by decide +kernel
theorem obstruction93 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : Arrow G r 3 2) (htb : Arrow G r 0 3) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec93 mismatch93 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hba (feed hya emptyFeed))
    · exact (feed htb emptyFeed)

def spec94 : Plan 0 := ![[], [], [.inl 3], [.inl 0, .inl 1]]
theorem mismatch94 : Fails spec94 := by decide +kernel
theorem obstruction94 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : Arrow G r 3 2) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec94 mismatch94 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hba emptyFeed)
    · exact (feed htb (feed hyb emptyFeed))

def spec95 : Plan 0 := ![[], [.inl 0], [.inl 3], [.inl 1]]
theorem mismatch95 : Fails spec95 := by decide +kernel
theorem obstruction95 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : Arrow G r 3 2) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec95 mismatch95 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hty emptyFeed)
    · exact (feed hba emptyFeed)
    · exact (feed hyb emptyFeed)

def spec96 : Plan 0 := ![[], [.inl 3], [.inl 0], [.inl 0]]
theorem mismatch96 : Fails spec96 := by decide +kernel
theorem obstruction96 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : Arrow G r 3 1) (hta : Arrow G r 0 2) (htb : Arrow G r 0 3) : False := by
  refine reject acy hr hv spec96 mismatch96 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed htb emptyFeed)

def spec97 : Plan 0 := ![[], [.inl 3], [.inl 1], [.inl 0]]
theorem mismatch97 : Fails spec97 := by decide +kernel
theorem obstruction97 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : Arrow G r 3 1) (htb : Arrow G r 0 3) (hya : Arrow G r 1 2) : False := by
  refine reject acy hr hv spec97 mismatch97 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hby emptyFeed)
    · exact (feed hya emptyFeed)
    · exact (feed htb emptyFeed)

def spec98 : Plan 0 := ![[], [], [.inl 0], [.inl 0, .inl 1]]
theorem mismatch98 : Fails spec98 := by decide +kernel
theorem obstruction98 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : Arrow G r 0 2) (htb : Arrow G r 0 3) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec98 mismatch98 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hta emptyFeed)
    · exact (feed htb (feed hyb emptyFeed))

def spec99 : Plan 0 := ![[], [.inl 0], [.inl 0], [.inl 1]]
theorem mismatch99 : Fails spec99 := by decide +kernel
theorem obstruction99 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : Arrow G r 0 2) (hty : Arrow G r 0 1) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec99 mismatch99 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact (feed hty emptyFeed)
    · exact (feed hta emptyFeed)
    · exact (feed hyb emptyFeed)

def spec100 : Plan 0 := ![[], [], [.inl 1], [.inl 0, .inl 1]]
theorem mismatch100 : Fails spec100 := by decide +kernel
theorem obstruction100 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (htb : Arrow G r 0 3) (hya : Arrow G r 1 2) (hyb : Arrow G r 1 3) : False := by
  refine reject acy hr hv spec100 mismatch100 ![] ?_ ?_
  · exact fun i => Fin.elim0 i
  · apply four
    · exact emptyFeed
    · exact emptyFeed
    · exact (feed hya emptyFeed)
    · exact (feed htb (feed hyb emptyFeed))

end

/- Sufficient sets of absent paths. In each case the displayed cuts
supply all atoms of one disjunct of the criterion. -/
section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem cover0 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hay : ¬ Arrow G r 2 1) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inl ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {2}) (Z := {3})
      (L := {0, 1, 3}) (M := {2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hat) (eachInsert (eachLast hay) (eachLast (eachLast hab)))))
      (side {0, 1} (by decide) (eachLast (eachInsert hta (eachLast hya))))
      (eachInsert (eachLast (nrev hAT)) (eachInsert (eachLast (nrev hAY)) (eachLast (eachLast (nrev hAB))))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachLast (eachInsert hyt (eachLast hbt))))
      (side ∅ (by decide) (eachInsert eachNone (eachInsert eachNone (eachLast eachNone))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))

theorem cover1 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hAY : ¬ Fork G r 2 1) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hay : ¬ Arrow G r 2 1) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inl ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {2}) (Z := {3})
      (L := {0, 1, 3}) (M := {2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hat) (eachInsert (eachLast hay) (eachLast (eachLast hab)))))
      (side {0, 1} (by decide) (eachLast (eachInsert hta (eachLast hya))))
      (eachInsert (eachLast (nrev hAT)) (eachInsert (eachLast (nrev hAY)) (eachLast (eachLast (nrev hAB))))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0}) (M := {1, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachLast (eachInsert hyt (eachLast hbt))))
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (eachLast (eachInsert hTY (eachLast (nrev hAT)))))

theorem cover2 (hr : Function.Injective r)
    (hAT : ¬ Fork G r 2 0) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hat : ¬ Arrow G r 2 0) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hty : ¬ Arrow G r 0 1) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0} (by decide) (eachInsert (eachLast hty) (eachInsert (eachLast hta) (eachLast (eachLast htb)))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))
  · exact (noAnc hr (L := {1, 2, 3}) (by decide) (by decide)
      (side {0} (by decide) (eachInsert (eachLast hty) (eachInsert (eachLast hta) (eachLast (eachLast htb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachLast (eachLast hyt)))
      (side ∅ (by decide) (eachInsert eachNone (eachInsert eachNone (eachLast eachNone))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))

theorem cover3 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inl ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {2}) (Z := {3})
      (L := {0, 3}) (M := {2}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2} (by decide) (eachInsert (eachInsert hyt (eachLast hat)) (eachLast (eachInsert hyb (eachLast hab)))))
      (side {0, 1} (by decide) (eachLast (eachInsert hta (eachLast hya))))
      (eachInsert (eachLast (nrev hAT)) (eachLast (eachLast (nrev hAB)))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachLast (eachInsert hyt (eachLast hbt))))
      (side ∅ (by decide) (eachInsert eachNone (eachInsert eachNone (eachLast eachNone))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))

theorem cover4 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inl ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {2}) (Z := {3})
      (L := {0, 3}) (M := {2}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2} (by decide) (eachInsert (eachInsert hyt (eachLast hat)) (eachLast (eachInsert hyb (eachLast hab)))))
      (side {0, 1} (by decide) (eachLast (eachInsert hta (eachLast hya))))
      (eachInsert (eachLast (nrev hAT)) (eachLast (eachLast (nrev hAB)))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0}) (M := {1, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachLast (eachInsert hyt (eachLast hbt))))
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (eachLast (eachInsert hTY (eachLast (nrev hAT)))))

theorem cover5 (hr : Function.Injective r)
    (hAT : ¬ Fork G r 2 0) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hat : ¬ Arrow G r 2 0) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb)))))
      (eachLast (eachInsert (nrev hAT) (eachLast (nrev hBT)))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachLast (eachLast hyt)))
      (side ∅ (by decide) (eachInsert eachNone (eachInsert eachNone (eachLast eachNone))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))

theorem cover6 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hba : ¬ Arrow G r 3 2) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inr ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {3}) (Z := {0, 2})
      (L := {1, 2}) (M := {0, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hyb))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hBY))) (eachLast (eachInsert hAT (eachLast hAB)))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0, 3}) (M := {1, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hyb))))
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (eachInsert (eachInsert hTY (eachLast (nrev hAT))) (eachLast (eachInsert hBY (eachLast (nrev hAB))))))

theorem cover7 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hba : ¬ Arrow G r 3 2) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (hty : ¬ Arrow G r 0 1) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inr ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {3}) (Z := {0, 2})
      (L := {1, 2}) (M := {0, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hyb))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hBY))) (eachLast (eachInsert hAT (eachLast hAB)))))
  · exact (noAnc hr (L := {1, 2}) (by decide) (by decide)
      (side {0, 3} (by decide) (eachInsert (eachInsert hty (eachLast hby)) (eachLast (eachInsert hta (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0, 3}) (M := {1, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hyb))))
      (side {3} (by decide) (eachInsert (eachLast hby) (eachLast (eachLast hba))))
      (eachInsert (eachInsert hTY (eachLast (nrev hAT))) (eachLast (eachInsert hBY (eachLast (nrev hAB))))))

theorem cover8 (hr : Function.Injective r)
    (hAY : ¬ Fork G r 2 1) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hba : ¬ Arrow G r 3 2) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inr ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {3}) (Z := {0, 2})
      (L := {1}) (M := {0, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {3} (by decide) (eachLast (eachLast hby)))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (eachLast (eachInsert (nrev hTY) (eachInsert (nrev hAY) (eachLast (nrev hBY))))))
  · exact (noAnc hr (L := {2}) (by decide) (by decide)
      (side {0, 1, 3} (by decide) (eachLast (eachInsert hta (eachInsert hya (eachLast hba))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0, 2, 3}) (M := {1}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (side {3} (by decide) (eachLast (eachLast hby)))
      (eachInsert (eachLast hTY) (eachInsert (eachLast hAY) (eachLast (eachLast hBY)))))

theorem cover9 (hr : Function.Injective r)
    (hAY : ¬ Fork G r 2 1) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hby : ¬ Arrow G r 3 1) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inl ⟨.inr ?_,?_,?_⟩
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {3}) (Z := {0, 2})
      (L := {1}) (M := {0, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {3} (by decide) (eachLast (eachLast hby)))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (eachLast (eachInsert (nrev hTY) (eachInsert (nrev hAY) (eachLast (nrev hBY))))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2})
      (L := {0, 2, 3}) (M := {1}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (side {3} (by decide) (eachLast (eachLast hby)))
      (eachInsert (eachLast hTY) (eachInsert (eachLast hAY) (eachLast (eachLast hBY)))))

theorem cover10 (hr : Function.Injective r)
    (hAY : ¬ Fork G r 2 1) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hay : ¬ Arrow G r 2 1) (hby : ¬ Arrow G r 3 1) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inl ⟨?_,?_⟩)
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2, 3}) (Z := {0})
      (L := {1}) (M := {0, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {2, 3} (by decide) (eachLast (eachInsert hay (eachLast hby))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (eachLast (eachInsert (nrev hTY) (eachInsert (nrev hAY) (eachLast (nrev hBY))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := ∅)
      (L := {0, 2, 3}) (M := {1}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (side {2, 3} (by decide) (eachLast (eachInsert hay (eachLast hby))))
      (eachInsert (eachLast hTY) (eachInsert (eachLast hAY) (eachLast (eachLast hBY)))))

theorem cover11 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0, 2}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachInsert (eachInsert hyt (eachLast hbt)) (eachLast (eachInsert hya (eachLast hba)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachInsert (eachLast (nrev hBT)) (eachLast (eachLast hAB))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0, 2}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (side ∅ (by decide) (eachInsert eachNone (eachLast eachNone)))
      (eachInsert (eachInsert hTY (eachLast (nrev hBT))) (eachLast (eachInsert hAY (eachLast hAB)))))

theorem cover12 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAT : ¬ Fork G r 2 0) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0, 2}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachInsert (eachInsert hyt (eachLast hbt)) (eachLast (eachInsert hya (eachLast hba)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachInsert (eachLast (nrev hBT)) (eachLast (eachLast hAB))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0}) (M := {1, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachLast (eachLast hyt)))
      (side ∅ (by decide) (eachInsert eachNone (eachInsert eachNone (eachLast eachNone))))
      (eachLast (eachInsert hTY (eachInsert (nrev hAT) (eachLast (nrev hBT))))))

theorem cover13 (hr : Function.Injective r)
    (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachLast (eachLast (nrev hBT))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0, 2, 3}) (M := {1}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (side ∅ (by decide) (eachLast eachNone))
      (eachInsert (eachLast hTY) (eachInsert (eachLast hAY) (eachLast (eachLast hBY)))))

theorem cover14 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hbt : ¬ Arrow G r 3 0) (hta : ¬ Arrow G r 0 2) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inl ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachLast (eachLast (nrev hBT))))
  · exact (noAnc hr (L := {2, 3}) (by decide) (by decide)
      (side {0, 1} (by decide) (eachInsert (eachInsert hta (eachLast hya)) (eachLast (eachInsert htb (eachLast hyb))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {2, 3})
      (L := {0, 2}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (side ∅ (by decide) (eachInsert eachNone (eachLast eachNone)))
      (eachInsert (eachInsert hTY (eachLast (nrev hBT))) (eachLast (eachInsert hAY (eachLast hAB)))))

theorem cover15 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hay : ¬ Arrow G r 2 1) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (htb : ¬ Arrow G r 0 3) (hty : ¬ Arrow G r 0 1) (hya : ¬ Arrow G r 1 2) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inr ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0, 2}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachInsert (eachInsert hyt (eachLast hbt)) (eachLast (eachInsert hya (eachLast hba)))))
      (side {0, 2} (by decide) (eachInsert (eachInsert hty (eachLast hay)) (eachLast (eachInsert htb (eachLast hab)))))
      (eachInsert (eachInsert hTY (eachLast (nrev hBT))) (eachLast (eachInsert hAY (eachLast hAB)))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2}) (Z := {0, 3})
      (L := {1, 3}) (M := {0, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hAY))) (eachLast (eachInsert hBT (eachLast (nrev hAB))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {3})
      (L := {0, 2}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (eachInsert (eachInsert hTY (eachLast (nrev hBT))) (eachLast (eachInsert hAY (eachLast hAB)))))

theorem cover16 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hay : ¬ Arrow G r 2 1) (hbt : ¬ Arrow G r 3 0) (htb : ¬ Arrow G r 0 3) (hty : ¬ Arrow G r 0 1) (hya : ¬ Arrow G r 1 2) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inr ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 2} (by decide) (eachInsert (eachInsert hty (eachLast hay)) (eachLast (eachInsert htb (eachLast hab)))))
      (eachLast (eachInsert hTY (eachLast (nrev hBT)))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2}) (Z := {0, 3})
      (L := {1, 3}) (M := {0, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hAY))) (eachLast (eachInsert hBT (eachLast (nrev hAB))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {3})
      (L := {0}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2} (by decide) (eachLast (eachInsert hyt (eachLast hat))))
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (eachLast (eachInsert hTY (eachLast (nrev hBT)))))

theorem cover17 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hay : ¬ Arrow G r 2 1) (hba : ¬ Arrow G r 3 2) (hbt : ¬ Arrow G r 3 0) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inr ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0, 2}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 3} (by decide) (eachInsert (eachInsert hyt (eachLast hbt)) (eachLast (eachInsert hya (eachLast hba)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachInsert (eachLast (nrev hBT)) (eachLast (eachLast hAB))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2}) (Z := {0, 3})
      (L := {1, 3}) (M := {0, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hAY))) (eachLast (eachInsert hBT (eachLast (nrev hAB))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {3})
      (L := {0, 2}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (eachInsert (eachInsert hTY (eachLast (nrev hBT))) (eachLast (eachInsert hAY (eachLast hAB)))))

theorem cover18 (hr : Function.Injective r)
    (hAB : ¬ Fork G r 2 3) (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hay : ¬ Arrow G r 2 1) (hbt : ¬ Arrow G r 3 0) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inr ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachLast (eachLast (nrev hBT))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2}) (Z := {0, 3})
      (L := {1, 3}) (M := {0, 2}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachLast (eachLast hya))))
      (eachInsert (eachInsert (nrev hTY) (eachLast (nrev hAY))) (eachLast (eachInsert hBT (eachLast (nrev hAB))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {3})
      (L := {0}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2} (by decide) (eachLast (eachInsert hyt (eachLast hat))))
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (eachLast (eachInsert hTY (eachLast (nrev hBT)))))

theorem cover19 (hr : Function.Injective r)
    (hAY : ¬ Fork G r 2 1) (hBT : ¬ Fork G r 3 0) (hBY : ¬ Fork G r 3 1) (hTY : ¬ Fork G r 0 1) (hab : ¬ Arrow G r 2 3) (hat : ¬ Arrow G r 2 0) (hay : ¬ Arrow G r 2 1) (hbt : ¬ Arrow G r 3 0) (htb : ¬ Arrow G r 0 3) (hya : ¬ Arrow G r 1 2) (hyb : ¬ Arrow G r 1 3) (hyt : ¬ Arrow G r 1 0) : C.Holds G r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  refine .inr (.inr (.inr ⟨?_,?_,?_⟩))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {0}) (T := {3}) (Z := ∅)
      (L := {0}) (M := {3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2, 3} (by decide) (eachLast (eachInsert hyt (eachInsert hat (eachLast hbt)))))
      (side {0, 1, 2} (by decide) (eachLast (eachInsert htb (eachInsert hyb (eachLast hab)))))
      (eachLast (eachLast (nrev hBT))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := ∅) (S := {1}) (T := {2}) (Z := {0, 3})
      (L := {1}) (M := {0, 2, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {2} (by decide) (eachLast (eachLast hay)))
      (side {1} (by decide) (eachInsert (eachLast hyt) (eachInsert (eachLast hya) (eachLast (eachLast hyb)))))
      (eachLast (eachInsert (nrev hTY) (eachInsert (nrev hAY) (eachLast (nrev hBY))))))
  · simpa only [image_insert,image_singleton,image_empty,under_empty] using
      (cut hr (U := {0}) (S := {0}) (T := {1}) (Z := {3})
      (L := {0}) (M := {1, 3}) (by decide) (by decide) (by decide) (by decide)
      (side {1, 2} (by decide) (eachLast (eachInsert hyt (eachLast hat))))
      (side {2} (by decide) (eachInsert (eachLast hay) (eachLast (eachLast hab))))
      (eachLast (eachInsert hTY (eachLast (nrev hBT)))))

end

/- Split on path existence, stopping as soon as the known paths force
a local obstruction or the missing paths certify the required cuts. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  by_cases hyb : Arrow G r 1 3
  · by_cases htb : Arrow G r 0 3
    · by_cases hat : Arrow G r 2 0
      · exact (obstruction85 acy hr hv hat htb hyb).elim
      · by_cases hta : Arrow G r 0 2
        · exact (obstruction98 acy hr hv hta htb hyb).elim
        · by_cases hAT : Fork G r 2 0
          · exact (obstruction41 acy hr hv hAT htb hyb).elim
          · by_cases hba : Arrow G r 3 2
            · exact (obstruction94 acy hr hv hba htb hyb).elim
            · by_cases hAB : Fork G r 2 3
              · exact (obstruction31 acy hr hv hAB htb hyb).elim
              · by_cases hya : Arrow G r 1 2
                · exact (obstruction100 acy hr hv htb hya hyb).elim
                · by_cases hab : Arrow G r 2 3
                  · exact (obstruction77 acy hr hv hab htb hyb).elim
                  · by_cases hay : Arrow G r 2 1
                    · exact (obstruction89 acy hr hv hay htb hyb).elim
                    · by_cases hbt : Arrow G r 3 0
                      · exact (obstruction9 acy hr hv hbt hyb).elim
                      · by_cases hAY : Fork G r 2 1
                        · exact (obstruction49 acy hr hv hAY htb hyb).elim
                        · by_cases hyt : Arrow G r 1 0
                          · exact (obstruction1 acy hr hv hyt).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · by_cases hby : Arrow G r 3 1
                              · by_cases hBT : Fork G r 3 0
                                · exact (obstruction5 acy hr hv hBT hby).elim
                                · exact cover0 hr hAB hAT hAY hBT hTY hab hat hay hba hbt hta hya hyt
                              · exact cover1 hr hAB hAT hAY hTY hab hat hay hba hbt hby hta hya hyt
    · by_cases hBT : Fork G r 3 0
      · by_cases hat : Arrow G r 2 0
        · exact (obstruction57 acy hr hv hBT hat hyb).elim
        · by_cases hAT : Fork G r 2 0
          · exact (obstruction34 acy hr hv hAT hBT hyb).elim
          · by_cases hta : Arrow G r 0 2
            · exact (obstruction61 acy hr hv hBT hta hyb).elim
            · by_cases hya : Arrow G r 1 2
              · exact (obstruction62 acy hr hv hBT hya hyb).elim
              · by_cases hAY : Fork G r 2 1
                · exact (obstruction44 acy hr hv hAY hBT hyb).elim
                · by_cases hab : Arrow G r 2 3
                  · exact (obstruction56 acy hr hv hBT hab hyb).elim
                  · by_cases hbt : Arrow G r 3 0
                    · exact (obstruction9 acy hr hv hbt hyb).elim
                    · by_cases hba : Arrow G r 3 2
                      · exact (obstruction60 acy hr hv hBT hba hyb).elim
                      · by_cases hAB : Fork G r 2 3
                        · exact (obstruction20 acy hr hv hAB hBT hyb).elim
                        · by_cases hay : Arrow G r 2 1
                          · exact (obstruction58 acy hr hv hBT hay hyb).elim
                          · by_cases hyt : Arrow G r 1 0
                            · exact (obstruction1 acy hr hv hyt).elim
                            · by_cases hby : Arrow G r 3 1
                              · exact (obstruction5 acy hr hv hBT hby).elim
                              · by_cases hTY : Fork G r 0 1
                                · exact (obstruction0 acy hr hv hTY).elim
                                · exact cover1 hr hAB hAT hAY hTY hab hat hay hba hbt hby hta hya hyt
      · by_cases hat : Arrow G r 2 0
        · by_cases hAB : Fork G r 2 3
          · exact (obstruction26 acy hr hv hAB hat hyb).elim
          · by_cases hty : Arrow G r 0 1
            · exact (obstruction86 acy hr hv hat hty hyb).elim
            · by_cases hya : Arrow G r 1 2
              · exact (obstruction87 acy hr hv hat hya hyb).elim
              · by_cases hab : Arrow G r 2 3
                · exact (obstruction73 acy hr hv hab hat hyb).elim
                · by_cases hAY : Fork G r 2 1
                  · exact (obstruction46 acy hr hv hAY hat hyb).elim
                  · by_cases hay : Arrow G r 2 1
                    · exact (obstruction79 acy hr hv hat hay hyb).elim
                    · by_cases hbt : Arrow G r 3 0
                      · exact (obstruction9 acy hr hv hbt hyb).elim
                      · by_cases hba : Arrow G r 3 2
                        · exact (obstruction82 acy hr hv hat hba hyb).elim
                        · by_cases hyt : Arrow G r 1 0
                          · exact (obstruction1 acy hr hv hyt).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · exact cover15 hr hAB hAY hBT hTY hab hay hba hbt htb hty hya hyt
        · by_cases hty : Arrow G r 0 1
          · by_cases hta : Arrow G r 0 2
            · exact (obstruction99 acy hr hv hta hty hyb).elim
            · by_cases hAT : Fork G r 2 0
              · exact (obstruction42 acy hr hv hAT hty hyb).elim
              · by_cases hbt : Arrow G r 3 0
                · exact (obstruction9 acy hr hv hbt hyb).elim
                · by_cases hyt : Arrow G r 1 0
                  · exact (obstruction1 acy hr hv hyt).elim
                  · by_cases hya : Arrow G r 1 2
                    · exact (obstruction11 acy hr hv hty hya).elim
                    · by_cases hay : Arrow G r 2 1
                      · exact (obstruction90 acy hr hv hay hty hyb).elim
                      · by_cases hab : Arrow G r 2 3
                        · exact (obstruction78 acy hr hv hab hty hyb).elim
                        · by_cases hba : Arrow G r 3 2
                          · exact (obstruction95 acy hr hv hba hty hyb).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · by_cases hAY : Fork G r 2 1
                              · exact (obstruction50 acy hr hv hAY hty hyb).elim
                              · by_cases hAB : Fork G r 2 3
                                · exact (obstruction32 acy hr hv hAB hty hyb).elim
                                · exact cover0 hr hAB hAT hAY hBT hTY hab hat hay hba hbt hta hya hyt
          · by_cases hbt : Arrow G r 3 0
            · exact (obstruction9 acy hr hv hbt hyb).elim
            · by_cases hta : Arrow G r 0 2
              · by_cases hab : Arrow G r 2 3
                · exact (obstruction76 acy hr hv hab hta hyb).elim
                · by_cases hAB : Fork G r 2 3
                  · exact (obstruction29 acy hr hv hAB hta hyb).elim
                  · by_cases hya : Arrow G r 1 2
                    · exact (obstruction10 acy hr hv hta hya).elim
                    · by_cases hay : Arrow G r 2 1
                      · exact (obstruction7 acy hr hv hay hta).elim
                      · by_cases hAY : Fork G r 2 1
                        · exact (obstruction4 acy hr hv hAY hta).elim
                        · by_cases hyt : Arrow G r 1 0
                          · exact (obstruction1 acy hr hv hyt).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · exact cover16 hr hAB hAY hBT hTY hab hat hay hbt htb hty hya hyt
              · by_cases hAT : Fork G r 2 0
                · by_cases hab : Arrow G r 2 3
                  · exact (obstruction38 acy hr hv hAT hab hyb).elim
                  · by_cases hAB : Fork G r 2 3
                    · exact (obstruction13 acy hr hv hAB hAT hyb).elim
                    · by_cases hyt : Arrow G r 1 0
                      · exact (obstruction1 acy hr hv hyt).elim
                      · by_cases hya : Arrow G r 1 2
                        · exact (obstruction3 acy hr hv hAT hya).elim
                        · by_cases hay : Arrow G r 2 1
                          · exact (obstruction39 acy hr hv hAT hay hyb).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · by_cases hAY : Fork G r 2 1
                              · exact (obstruction2 acy hr hv hAT hAY).elim
                              · exact cover16 hr hAB hAY hBT hTY hab hat hay hbt htb hty hya hyt
                · by_cases hyt : Arrow G r 1 0
                  · exact (obstruction1 acy hr hv hyt).elim
                  · by_cases hTY : Fork G r 0 1
                    · exact (obstruction0 acy hr hv hTY).elim
                    · exact cover2 hr hAT hBT hTY hat hbt hta htb hty hyt
  · by_cases hBY : Fork G r 3 1
    · by_cases htb : Arrow G r 0 3
      · by_cases hya : Arrow G r 1 2
        · exact (obstruction71 acy hr hv hBY htb hya).elim
        · by_cases hAB : Fork G r 2 3
          · exact (obstruction23 acy hr hv hAB hBY htb).elim
          · by_cases hba : Arrow G r 3 2
            · exact (obstruction69 acy hr hv hBY hba htb).elim
            · by_cases hab : Arrow G r 2 3
              · exact (obstruction65 acy hr hv hBY hab htb).elim
              · by_cases hta : Arrow G r 0 2
                · exact (obstruction70 acy hr hv hBY hta htb).elim
                · by_cases hAT : Fork G r 2 0
                  · exact (obstruction36 acy hr hv hAT hBY htb).elim
                  · by_cases hat : Arrow G r 2 0
                    · exact (obstruction67 acy hr hv hBY hat htb).elim
                    · by_cases hbt : Arrow G r 3 0
                      · exact (obstruction6 acy hr hv hBY hbt).elim
                      · by_cases hyt : Arrow G r 1 0
                        · exact (obstruction1 acy hr hv hyt).elim
                        · by_cases hTY : Fork G r 0 1
                          · exact (obstruction0 acy hr hv hTY).elim
                          · by_cases hby : Arrow G r 3 1
                            · by_cases hBT : Fork G r 3 0
                              · exact (obstruction5 acy hr hv hBT hby).elim
                              · exact cover3 hr hAB hAT hBT hTY hab hat hba hbt hta hya hyb hyt
                            · exact cover4 hr hAB hAT hTY hab hat hba hbt hby hta hya hyb hyt
      · by_cases hBT : Fork G r 3 0
        · by_cases hya : Arrow G r 1 2
          · exact (obstruction55 acy hr hv hBT hBY hya).elim
          · by_cases hAB : Fork G r 2 3
            · exact (obstruction18 acy hr hv hAB hBT hBY).elim
            · by_cases hab : Arrow G r 2 3
              · exact (obstruction51 acy hr hv hBT hBY hab).elim
              · by_cases hba : Arrow G r 3 2
                · exact (obstruction53 acy hr hv hBT hBY hba).elim
                · by_cases hta : Arrow G r 0 2
                  · exact (obstruction54 acy hr hv hBT hBY hta).elim
                  · by_cases hbt : Arrow G r 3 0
                    · exact (obstruction6 acy hr hv hBY hbt).elim
                    · by_cases hAT : Fork G r 2 0
                      · exact (obstruction33 acy hr hv hAT hBT hBY).elim
                      · by_cases hyt : Arrow G r 1 0
                        · exact (obstruction1 acy hr hv hyt).elim
                        · by_cases hat : Arrow G r 2 0
                          · exact (obstruction52 acy hr hv hBT hBY hat).elim
                          · by_cases hby : Arrow G r 3 1
                            · exact (obstruction5 acy hr hv hBT hby).elim
                            · by_cases hTY : Fork G r 0 1
                              · exact (obstruction0 acy hr hv hTY).elim
                              · exact cover4 hr hAB hAT hTY hab hat hba hbt hby hta hya hyb hyt
        · by_cases hbt : Arrow G r 3 0
          · exact (obstruction6 acy hr hv hBY hbt).elim
          · by_cases hat : Arrow G r 2 0
            · by_cases hya : Arrow G r 1 2
              · exact (obstruction68 acy hr hv hBY hat hya).elim
              · by_cases hAB : Fork G r 2 3
                · exact (obstruction21 acy hr hv hAB hBY hat).elim
                · by_cases hab : Arrow G r 2 3
                  · exact (obstruction63 acy hr hv hBY hab hat).elim
                  · by_cases hba : Arrow G r 3 2
                    · exact (obstruction66 acy hr hv hBY hat hba).elim
                    · by_cases hyt : Arrow G r 1 0
                      · exact (obstruction1 acy hr hv hyt).elim
                      · by_cases hTY : Fork G r 0 1
                        · exact (obstruction0 acy hr hv hTY).elim
                        · by_cases hAY : Fork G r 2 1
                          · by_cases hta : Arrow G r 0 2
                            · exact (obstruction4 acy hr hv hAY hta).elim
                            · by_cases hAT : Fork G r 2 0
                              · exact (obstruction2 acy hr hv hAT hAY).elim
                              · exact cover12 hr hAB hAT hBT hTY hab hba hbt hta htb hya hyb hyt
                          · by_cases hta : Arrow G r 0 2
                            · by_cases hay : Arrow G r 2 1
                              · exact (obstruction7 acy hr hv hay hta).elim
                              · exact cover17 hr hAB hAY hBT hTY hab hay hba hbt htb hya hyb hyt
                            · exact cover11 hr hAB hAY hBT hTY hab hba hbt hta htb hya hyb hyt
            · by_cases hta : Arrow G r 0 2
              · by_cases hab : Arrow G r 2 3
                · exact (obstruction64 acy hr hv hBY hab hta).elim
                · by_cases hya : Arrow G r 1 2
                  · exact (obstruction10 acy hr hv hta hya).elim
                  · by_cases hAY : Fork G r 2 1
                    · exact (obstruction4 acy hr hv hAY hta).elim
                    · by_cases hAB : Fork G r 2 3
                      · exact (obstruction22 acy hr hv hAB hBY hta).elim
                      · by_cases hyt : Arrow G r 1 0
                        · exact (obstruction1 acy hr hv hyt).elim
                        · by_cases hay : Arrow G r 2 1
                          · exact (obstruction7 acy hr hv hay hta).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · exact cover18 hr hAB hAY hBT hTY hab hat hay hbt htb hya hyb hyt
              · by_cases hAT : Fork G r 2 0
                · by_cases hya : Arrow G r 1 2
                  · exact (obstruction3 acy hr hv hAT hya).elim
                  · by_cases hab : Arrow G r 2 3
                    · exact (obstruction35 acy hr hv hAT hBY hab).elim
                    · by_cases hyt : Arrow G r 1 0
                      · exact (obstruction1 acy hr hv hyt).elim
                      · by_cases hTY : Fork G r 0 1
                        · exact (obstruction0 acy hr hv hTY).elim
                        · by_cases hAY : Fork G r 2 1
                          · exact (obstruction2 acy hr hv hAT hAY).elim
                          · by_cases hAB : Fork G r 2 3
                            · exact (obstruction12 acy hr hv hAB hAT hBY).elim
                            · exact cover14 hr hAB hAY hBT hTY hab hat hbt hta htb hya hyb hyt
                · by_cases hyt : Arrow G r 1 0
                  · exact (obstruction1 acy hr hv hyt).elim
                  · by_cases hTY : Fork G r 0 1
                    · exact (obstruction0 acy hr hv hTY).elim
                    · by_cases hya : Arrow G r 1 2
                      · by_cases hty : Arrow G r 0 1
                        · exact (obstruction11 acy hr hv hty hya).elim
                        · exact cover2 hr hAT hBT hTY hat hbt hta htb hty hyt
                      · exact cover5 hr hAT hBT hTY hat hbt hta htb hya hyb hyt
    · by_cases hya : Arrow G r 1 2
      · by_cases hta : Arrow G r 0 2
        · exact (obstruction10 acy hr hv hta hya).elim
        · by_cases hAT : Fork G r 2 0
          · exact (obstruction3 acy hr hv hAT hya).elim
          · by_cases hby : Arrow G r 3 1
            · by_cases htb : Arrow G r 0 3
              · exact (obstruction97 acy hr hv hby htb hya).elim
              · by_cases hat : Arrow G r 2 0
                · exact (obstruction84 acy hr hv hat hby hya).elim
                · by_cases hbt : Arrow G r 3 0
                  · exact (obstruction8 acy hr hv hbt hby).elim
                  · by_cases hBT : Fork G r 3 0
                    · exact (obstruction5 acy hr hv hBT hby).elim
                    · by_cases hty : Arrow G r 0 1
                      · exact (obstruction11 acy hr hv hty hya).elim
                      · by_cases hyt : Arrow G r 1 0
                        · exact (obstruction1 acy hr hv hyt).elim
                        · by_cases hTY : Fork G r 0 1
                          · exact (obstruction0 acy hr hv hTY).elim
                          · exact cover2 hr hAT hBT hTY hat hbt hta htb hty hyt
            · by_cases hba : Arrow G r 3 2
              · by_cases htb : Arrow G r 0 3
                · exact (obstruction93 acy hr hv hba htb hya).elim
                · by_cases hat : Arrow G r 2 0
                  · exact (obstruction81 acy hr hv hat hba hya).elim
                  · by_cases hbt : Arrow G r 3 0
                    · exact (obstruction91 acy hr hv hba hbt hya).elim
                    · by_cases hBT : Fork G r 3 0
                      · exact (obstruction59 acy hr hv hBT hba hya).elim
                      · by_cases hty : Arrow G r 0 1
                        · exact (obstruction11 acy hr hv hty hya).elim
                        · by_cases hyt : Arrow G r 1 0
                          · exact (obstruction1 acy hr hv hyt).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · exact cover2 hr hAT hBT hTY hat hbt hta htb hty hyt
              · by_cases hAB : Fork G r 2 3
                · by_cases htb : Arrow G r 0 3
                  · exact (obstruction30 acy hr hv hAB htb hya).elim
                  · by_cases hat : Arrow G r 2 0
                    · exact (obstruction25 acy hr hv hAB hat hya).elim
                    · by_cases hbt : Arrow G r 3 0
                      · exact (obstruction27 acy hr hv hAB hbt hya).elim
                      · by_cases hBT : Fork G r 3 0
                        · exact (obstruction19 acy hr hv hAB hBT hya).elim
                        · by_cases hty : Arrow G r 0 1
                          · exact (obstruction11 acy hr hv hty hya).elim
                          · by_cases hyt : Arrow G r 1 0
                            · exact (obstruction1 acy hr hv hyt).elim
                            · by_cases hTY : Fork G r 0 1
                              · exact (obstruction0 acy hr hv hTY).elim
                              · exact cover2 hr hAT hBT hTY hat hbt hta htb hty hyt
                · by_cases hty : Arrow G r 0 1
                  · exact (obstruction11 acy hr hv hty hya).elim
                  · by_cases hyt : Arrow G r 1 0
                    · exact (obstruction1 acy hr hv hyt).elim
                    · by_cases hTY : Fork G r 0 1
                      · exact (obstruction0 acy hr hv hTY).elim
                      · exact cover7 hr hAB hAT hBY hTY hba hby hta hty hyb hyt
      · by_cases hby : Arrow G r 3 1
        · by_cases htb : Arrow G r 0 3
          · by_cases hba : Arrow G r 3 2
            · exact (obstruction92 acy hr hv hba hby htb).elim
            · by_cases hta : Arrow G r 0 2
              · exact (obstruction96 acy hr hv hby hta htb).elim
              · by_cases hAB : Fork G r 2 3
                · exact (obstruction28 acy hr hv hAB hby htb).elim
                · by_cases hab : Arrow G r 2 3
                  · exact (obstruction75 acy hr hv hab hby htb).elim
                  · by_cases hAT : Fork G r 2 0
                    · exact (obstruction40 acy hr hv hAT hby htb).elim
                    · by_cases hyt : Arrow G r 1 0
                      · exact (obstruction1 acy hr hv hyt).elim
                      · by_cases hat : Arrow G r 2 0
                        · exact (obstruction83 acy hr hv hat hby htb).elim
                        · by_cases hbt : Arrow G r 3 0
                          · exact (obstruction8 acy hr hv hbt hby).elim
                          · by_cases hTY : Fork G r 0 1
                            · exact (obstruction0 acy hr hv hTY).elim
                            · by_cases hBT : Fork G r 3 0
                              · exact (obstruction5 acy hr hv hBT hby).elim
                              · exact cover3 hr hAB hAT hBT hTY hab hat hba hbt hta hya hyb hyt
          · by_cases hbt : Arrow G r 3 0
            · exact (obstruction8 acy hr hv hbt hby).elim
            · by_cases hBT : Fork G r 3 0
              · exact (obstruction5 acy hr hv hBT hby).elim
              · by_cases hyt : Arrow G r 1 0
                · exact (obstruction1 acy hr hv hyt).elim
                · by_cases hTY : Fork G r 0 1
                  · exact (obstruction0 acy hr hv hTY).elim
                  · by_cases hat : Arrow G r 2 0
                    · by_cases hab : Arrow G r 2 3
                      · exact (obstruction72 acy hr hv hab hat hby).elim
                      · by_cases hba : Arrow G r 3 2
                        · exact (obstruction80 acy hr hv hat hba hby).elim
                        · by_cases hAB : Fork G r 2 3
                          · exact (obstruction24 acy hr hv hAB hat hby).elim
                          · by_cases hAY : Fork G r 2 1
                            · by_cases hta : Arrow G r 0 2
                              · exact (obstruction4 acy hr hv hAY hta).elim
                              · by_cases hAT : Fork G r 2 0
                                · exact (obstruction2 acy hr hv hAT hAY).elim
                                · exact cover12 hr hAB hAT hBT hTY hab hba hbt hta htb hya hyb hyt
                            · by_cases hta : Arrow G r 0 2
                              · by_cases hay : Arrow G r 2 1
                                · exact (obstruction7 acy hr hv hay hta).elim
                                · exact cover17 hr hAB hAY hBT hTY hab hay hba hbt htb hya hyb hyt
                              · exact cover11 hr hAB hAY hBT hTY hab hba hbt hta htb hya hyb hyt
                    · by_cases hta : Arrow G r 0 2
                      · by_cases hab : Arrow G r 2 3
                        · exact (obstruction74 acy hr hv hab hby hta).elim
                        · by_cases hAY : Fork G r 2 1
                          · exact (obstruction4 acy hr hv hAY hta).elim
                          · by_cases hay : Arrow G r 2 1
                            · exact (obstruction7 acy hr hv hay hta).elim
                            · exact cover19 hr hAY hBT hBY hTY hab hat hay hbt htb hya hyb hyt
                      · by_cases hAT : Fork G r 2 0
                        · by_cases hab : Arrow G r 2 3
                          · exact (obstruction37 acy hr hv hAT hab hby).elim
                          · by_cases hAY : Fork G r 2 1
                            · exact (obstruction2 acy hr hv hAT hAY).elim
                            · exact cover13 hr hAY hBT hBY hTY hab hat hbt hta htb hya hyb hyt
                        · exact cover5 hr hAT hBT hTY hat hbt hta htb hya hyb hyt
        · by_cases hAY : Fork G r 2 1
          · by_cases hta : Arrow G r 0 2
            · exact (obstruction4 acy hr hv hAY hta).elim
            · by_cases hba : Arrow G r 3 2
              · by_cases htb : Arrow G r 0 3
                · exact (obstruction48 acy hr hv hAY hba htb).elim
                · by_cases hat : Arrow G r 2 0
                  · exact (obstruction45 acy hr hv hAY hat hba).elim
                  · by_cases hbt : Arrow G r 3 0
                    · exact (obstruction47 acy hr hv hAY hba hbt).elim
                    · by_cases hBT : Fork G r 3 0
                      · exact (obstruction43 acy hr hv hAY hBT hba).elim
                      · by_cases hyt : Arrow G r 1 0
                        · exact (obstruction1 acy hr hv hyt).elim
                        · by_cases hTY : Fork G r 0 1
                          · exact (obstruction0 acy hr hv hTY).elim
                          · by_cases hAT : Fork G r 2 0
                            · exact (obstruction2 acy hr hv hAT hAY).elim
                            · exact cover5 hr hAT hBT hTY hat hbt hta htb hya hyb hyt
              · by_cases hAB : Fork G r 2 3
                · by_cases htb : Arrow G r 0 3
                  · exact (obstruction17 acy hr hv hAB hAY htb).elim
                  · by_cases hyt : Arrow G r 1 0
                    · exact (obstruction1 acy hr hv hyt).elim
                    · by_cases hat : Arrow G r 2 0
                      · exact (obstruction15 acy hr hv hAB hAY hat).elim
                      · by_cases hbt : Arrow G r 3 0
                        · exact (obstruction16 acy hr hv hAB hAY hbt).elim
                        · by_cases hTY : Fork G r 0 1
                          · exact (obstruction0 acy hr hv hTY).elim
                          · by_cases hAT : Fork G r 2 0
                            · exact (obstruction2 acy hr hv hAT hAY).elim
                            · by_cases hBT : Fork G r 3 0
                              · exact (obstruction14 acy hr hv hAB hAY hBT).elim
                              · exact cover5 hr hAT hBT hTY hat hbt hta htb hya hyb hyt
                · by_cases hyt : Arrow G r 1 0
                  · exact (obstruction1 acy hr hv hyt).elim
                  · by_cases hTY : Fork G r 0 1
                    · exact (obstruction0 acy hr hv hTY).elim
                    · by_cases hAT : Fork G r 2 0
                      · exact (obstruction2 acy hr hv hAT hAY).elim
                      · exact cover6 hr hAB hAT hBY hTY hba hby hta hya hyb hyt
          · by_cases hyt : Arrow G r 1 0
            · exact (obstruction1 acy hr hv hyt).elim
            · by_cases hTY : Fork G r 0 1
              · exact (obstruction0 acy hr hv hTY).elim
              · by_cases hay : Arrow G r 2 1
                · by_cases hta : Arrow G r 0 2
                  · exact (obstruction7 acy hr hv hay hta).elim
                  · by_cases hba : Arrow G r 3 2
                    · by_cases htb : Arrow G r 0 3
                      · exact (obstruction88 acy hr hv hay hba htb).elim
                      · exact cover9 hr hAY hBY hTY hby hta htb hya hyb hyt
                    · exact cover8 hr hAY hBY hTY hba hby hta hya hyb hyt
                · exact cover10 hr hAY hBY hTY hay hby hya hyb hyt


end IdTheory.Discovered.Shape31

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.C :=
  IdTheory.Discovered.Shape31.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape31.necessary

#print axioms IdTheory.Discovered.Shape31.necessary
