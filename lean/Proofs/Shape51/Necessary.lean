import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape51

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) (sum_{t} P(b | a, t) P(t) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.sum {0} (.mul (.prob 3 {0, 2}) (.mul (.prob 0 ∅) (.prob 1 {0, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {Y} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [1] [3, 0])))))
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

noncomputable section

variable {n : ℕ} {G H : Graph (Fin n)} {t a b y i j k l : Fin n}

-- Directed reachability includes the empty path. A fork consists of two
-- directed paths from a common source. Link also allows two forks meeting
-- at the conditioning variable, with all edges out of that variable cut.
inductive Pth (G : Graph (Fin n)) (i : Fin n) : Fin n → Prop
| id : Pth G i i
| snoc {j k : Fin n} : Pth G i j → j ∈ G k → Pth G i k

def Fork (G : Graph (Fin n)) (i j : Fin n) := ∃ k, Pth G k i ∧ Pth G k j
def Link (G : Graph (Fin n)) (t i j : Fin n) :=
  Fork (under G {t}) i j ∨ (Fork (under G {t}) i t ∧ Fork (under G {t}) j t)

theorem Pth.cat (p : Pth G i j) (q : Pth G j k) : Pth G i k := by
  induction q with
  | id => exact p
  | snoc _ e ih => exact ih.snoc e

theorem Pth.sub (p : Pth G i j) (s : G.Sub H) : Pth H i j := by
  induction p with
  | id => exact .id
  | snoc _ e ih => exact ih.snoc (s _ e)

theorem subU (G : Graph (Fin n)) (i : Fin n) : (under G {i}).Sub G :=
  fun _ _ e => (mem_sdiff.mp e).1

theorem subB (G : Graph (Fin n)) (i : Fin n) : (bar G {i}).Sub G := by
  intro j
  unfold bar
  split <;> simp

theorem Pth.cut (p : Pth G i j) (k : Fin n) :
    Pth (under G {k}) i j ∨ (Pth G i k ∧ Pth G k j) := by
  induction p with
  | id => exact .inl .id
  | @snoc u v q e ih =>
    rcases ih with h | ⟨h,r⟩
    · by_cases eq : u = k
      · subst u; exact .inr ⟨q, Pth.id.snoc e⟩
      exact .inl (h.snoc (mem_sdiff.mpr ⟨e, by simpa⟩))
    · exact .inr ⟨h, r.snoc e⟩

theorem Pth.clear (p : Pth G i j) (h : ¬ Pth G k j) : Pth (under G {k}) i j :=
  (p.cut k).resolve_right (fun e => h e.2)

theorem Pth.src (p : Pth (under G {i}) i j) : i = j := by
  generalize he : under G {i} = H at p
  induction p with
  | id => rfl
  | snoc _ e ih =>
    subst H
    exact False.elim ((mem_sdiff.mp e).2 (mem_singleton.mpr ih.symm))

theorem Pth.barOf (p : Pth (under G {k}) i j) (h : j ≠ k) :
    Pth (bar G {k}) i j := by
  generalize he : under G {k} = H at p
  induction p with
  | id => exact .id
  | snoc _ e ih =>
    subst H
    obtain ⟨e1,e2⟩ := mem_sdiff.mp e
    exact (ih (by simpa using e2)).snoc (by simpa [bar,h] using e1)

theorem Pth.underOf (p : Pth (bar G {k}) i j) (h : i ≠ k) :
    Pth (under G {k}) i j ∧ j ≠ k := by
  generalize he : bar G {k} = H at p
  induction p with
  | id => exact ⟨.id,h⟩
  | @snoc u v _ e ih =>
    subst H
    have hv : v ≠ k := by rintro rfl; simp [bar] at e
    exact ⟨ih.1.snoc (mem_sdiff.mpr ⟨subB _ _ _ e, by simpa using ih.2⟩),hv⟩

def Ranked (G : Graph (Fin n)) (r : Fin n → ℕ) := ∀ i, ∀ j ∈ G i, r j < r i

variable {r : Fin n → ℕ}
theorem Pth.le (p : Pth G i j) (hr : Ranked G r) : r i ≤ r j := by
  induction p with
  | id => exact le_rfl
  | snoc _ e ih => exact le_trans ih (hr _ _ e).le

theorem Pth.lt (p : Pth G i j) (hr : Ranked G r) (ne : i ≠ j) : r i < r j := by
  cases p with
  | id => contradiction
  | snoc q e => exact lt_of_le_of_lt (q.le hr) (hr _ _ e)

theorem Pth.toEnd (p : Pth G i j) (hr : Ranked G r) : Pth (under G {j}) i j := by
  cases p with
  | id => exact .id
  | snoc q e =>
    have h := hr _ _ e
    exact (q.clear (fun f => (not_le.mpr h) (f.le hr))).snoc
      (mem_sdiff.mpr ⟨e, fun f => (ne_of_lt h) (congrArg r (mem_singleton.mp f))⟩)

theorem Fork.flip (f : Fork G i j) : Fork G j i :=
  let ⟨k,h,g⟩ := f; ⟨k,g,h⟩

theorem Fork.push (f : Fork G i j) (p : Pth G j k) : Fork G i k :=
  let ⟨u,h,g⟩ := f; ⟨u,h,g.cat p⟩

theorem Fork.sub (f : Fork G i j) (s : G.Sub H) : Fork H i j :=
  let ⟨u,h,g⟩ := f; ⟨u,h.sub s,g.sub s⟩

theorem swapU (G : Graph (Fin n)) (i j : Fin n) :
    under (under G {i}) {j} = under (under G {j}) {i} := by
  funext x
  ext z
  simp [under, and_left_comm, and_comm]

theorem ancestorPath {S : Finset (Fin n)} (h : i ∈ ancestors G S) :
    ∃ j ∈ S, Pth G i j := by
  unfold ancestors at h
  generalize Fintype.card (Fin n) = m at h
  induction m generalizing i with
  | zero => exact ⟨i,h,.id⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases mem_union.mp h with h | h
    · exact ih h
    simp only [mem_filter,mem_univ,true_and] at h
    obtain ⟨u,hu,e⟩ := h
    obtain ⟨v,hv,p⟩ := ih hu
    exact ⟨v,hv,(Pth.id.snoc e).cat p⟩

theorem ancOne (h : i ∈ ancestors G {j}) : Pth G i j := by
  obtain ⟨k,hk,p⟩ := ancestorPath h
  rwa [mem_singleton.mp hk] at p

theorem terminal {S Z : Finset (Fin n)} (hz : Z ⊆ S) (p : Pth G i j) (hj : j ∈ S) :
    ∃ k ∈ S, Pth (under G Z) i k := by
  by_cases hh : ∃ k ∈ Z, Pth (under G Z) i k
  · obtain ⟨k,hk,q⟩ := hh
    exact ⟨k,hz hk,q⟩
  refine ⟨j,hj,?_⟩
  clear hj
  induction p with
  | id => exact .id
  | snoc _ e ih => exact ih.snoc (mem_sdiff.mpr ⟨e,fun h => hh ⟨_,h,ih⟩⟩)

-- Label the query and conditioning vertices so that forks in the cut graph
-- preserve labels. Every ancestor inherits a label by following a path to
-- its first terminal. Moral edges outside Z preserve this inherited label.
theorem separateDir {Z : Finset (Fin n)} (L : Fin n → Prop) (hi : L i) (hj : ¬ L j)
    (hh : ∀ u ∈ ({i} ∪ {j} ∪ Z : Finset _), ∀ v ∈ ({i} ∪ {j} ∪ Z : Finset _),
      Fork (under G Z) u v → L u → L v) :
    DSepDir G {i} {j} Z := by
  let S : Finset _ := {i} ∪ {j} ∪ Z
  let A := ancestors G S
  let R := fun x => ∃ u ∈ S, Pth (under G Z) x u ∧ L u
  have reach (x) (hx : x ∈ A) : ∃ u ∈ S, Pth (under G Z) x u := by
    obtain ⟨u,hu,p⟩ := ancestorPath hx
    exact terminal subset_union_right p hu
  have step (x z) (hz : z ∈ A) (hx : x ∉ Z) (e : x ∈ G z) : R x ↔ R z := by
    have p : Pth (under G Z) x z := .snoc .id (mem_sdiff.mpr ⟨e,hx⟩)
    constructor
    · rintro ⟨u,hu,q,lu⟩
      obtain ⟨v,hv,s⟩ := reach _ hz
      exact ⟨v,hv,s,hh u hu v hv ⟨x,q,p.cat s⟩ lu⟩
    · rintro ⟨v,hv,s,lv⟩
      exact ⟨v,hv,p.cat s,lv⟩
  have inv (m : ℕ) : ∀ x ∈ (addNeighbours G A Z)^[m] ({i} \ Z), x ∉ Z ∧ R x := by
    induction m with
    | zero =>
      intro x hx
      obtain ⟨h,hz⟩ := mem_sdiff.mp hx
      rw [mem_singleton.mp h] at *
      exact ⟨hz,i,by simp [S],.id,hi⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact ih _ h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨hz,u,hu,ua,xa,e⟩ := h
      obtain ⟨uz,ru⟩ := ih _ hu
      refine ⟨hz,?_⟩
      rcases e with e|e|⟨c,hc,e,f⟩
      · exact (step _ _ ua hz e).mpr ru
      · exact (step _ _ xa uz e).mp ru
      · exact (step _ _ hc hz f).mpr ((step _ _ hc uz e).mp ru)
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨u,hu,p,lu⟩ := (inv _ x hx).2
  exact hj (hh u hu j (by simp) ⟨x,p,by rw [mem_singleton.mp (mem_sdiff.mp hx').1]; exact .id⟩ lu)

theorem separate {Z : Finset (Fin n)} (L : Fin n → Prop) (hi : L i) (hj : ¬ L j)
    (hh : ∀ u ∈ ({i} ∪ {j} ∪ Z : Finset _), ∀ v ∈ ({i} ∪ {j} ∪ Z : Finset _),
      Fork (under G Z) u v → L u → L v) :
    DSep G {i} {j} Z := by
  refine ⟨separateDir L hi hj hh,separateDir (fun x => ¬ L x) hj (not_not.mpr hi) ?_⟩
  rw [union_comm ({j} : Finset _) {i}]
  exact fun u hu v hv f g e => g (hh v hv u hu f.flip e)

theorem sep0 (h : ¬ Fork G i j) : DSep G {i} {j} ∅ := by
  have ne : j ≠ i := by rintro rfl; exact h ⟨_,.id,.id⟩
  apply separate (fun x => x = i) rfl ne
  simp only [under_empty,mem_union,mem_singleton,notMem_empty,or_false]
  rintro u _ v (rfl|rfl) f rfl
  · rfl
  · exact (h f).elim

theorem sepAux {Z : Finset (Fin n)} (ht : t ∈ Z) (hy : y ∉ Z)
    (hai : a ≠ y) (hat : a ≠ t)
    (hs : ∀ u ∈ ({a} ∪ {y} ∪ Z : Finset _), u ≠ t → u ≠ y →
      ¬ (Fork (under G Z) u y ∨ (Fork (under G Z) u t ∧ Fork (under G Z) y t))) :
    DSep G {a} {y} Z := by
  let K := under G Z
  let L := fun x => x ≠ y ∧ (x = t → ¬ Fork K y t)
  apply separate L ⟨hai,fun e => (hat e).elim⟩ (fun h => h.1 rfl)
  intro u hu v hv f lu
  constructor
  · rintro rfl
    by_cases e : u = t
    · exact lu.2 e (e ▸ f.flip)
    exact hs _ hu e lu.1 (.inl f)
  · rintro rfl fy
    by_cases e : u = v
    · exact lu.2 e fy
    exact hs _ hu e lu.1 (.inr ⟨f,fy⟩)

theorem sep1 (ha : a ≠ t) (hy : y ≠ t) (hay : a ≠ y) (h : ¬ Link G t a y) :
    DSep G {a} {y} {t} := by
  apply sepAux (mem_singleton_self t) (by simpa) hay ha
  simp only [mem_union,mem_singleton]
  rintro u ((rfl|rfl)|rfl) ht hu
  · exact h
  · contradiction
  · contradiction

theorem sep2 (ha : a ≠ t) (hy : y ≠ t) (hay : a ≠ y) (hyb : y ≠ b)
    (p : Pth (under (under G {b}) {t}) a b) (h : ¬ Link (under G {b}) t b y) :
    DSep G {a} {y} {b,t} := by
  apply sepAux (Z := {b,t}) (t := t) (by simp) (by simp [hy,hyb]) hay ha
  have e : under G {b,t} = under (under G {b}) {t} := by
    funext x; ext z; simp [under,and_assoc]
  rw [e]
  simp only [mem_union,mem_singleton,mem_insert]
  rintro u ((rfl|rfl)|rfl|rfl) ht hu
  · rintro (f|⟨f,g⟩)
    · exact h (.inl (f.flip.push p).flip)
    · exact h (.inr ⟨(f.flip.push p).flip,g⟩)
  · contradiction
  · exact h
  · contradiction

theorem lineClear (p : Pth G i j) (hr : Ranked G r) (h : r k < r i) :
    Pth (under G {k}) i j :=
  (p.cut k).resolve_right (fun e => (not_le.mpr h) (e.1.le hr))

theorem noShortcut (hr : Ranked G r) (p : Pth G a b)
    (hta : r t < r a) (hab : r a < r b)
    (h1 : ¬ Fork (under G {t}) t a)
    (h2 : ¬ Link (under G {a}) t a b) (h3 : ¬ Link (under G {b}) t b y) :
    ¬ Link (under G {a}) t a y := by
  rintro (⟨u,pu,qu⟩|⟨f,_⟩)
  · rcases qu.cut b with e|⟨e,_⟩
    · have s : (under (under G {a}) {t}).Sub (under G {t}) :=
        fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp h).1).1,(mem_sdiff.mp h).2⟩
      apply h3
      left
      rw [swapU]
      have rr : Ranked (under G {t}) r := fun _ _ h => hr _ _ (subU _ _ _ h)
      have va := (pu.sub s).clear (k := b) (fun q => (not_le.mpr hab) (q.le rr))
      have vb := (lineClear p hr hta).toEnd rr
      exact ⟨u,va.cat vb,e.sub (fun _ _ h =>
        mem_sdiff.mpr ⟨s _ (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)⟩
    · exact h2 (.inl ⟨u,pu,e⟩)
  · rw [swapU] at f
    exact h1 (f.sub (subU _ _)).flip

def Forces (G : Graph (Fin n)) (t a b y : Fin n) : Prop :=
  ∀ H, Graph.Sub H G → Fork H t a → Link H t a b → Link H t b y → Pth H t y

-- The graph argument needs two consequences of universal validity.
-- Forces detects a directed path whenever the three dependencies survive
-- in a subgraph. The second hypothesis places A and B on every directed
-- treatment-to-outcome path in that order. Cutting outgoing edges at T,
-- A and B in turn then gives the required separations.
theorem assembleGraph {v : Fin 4 → Fin n} (hv : Function.Injective v)
    (hr : Ranked G r)
    (hf : Forces G (v 0) (v 2) (v 3) (v 1))
    (hc : Pth G (v 0) (v 1) → ¬ Pth (under G {v 2}) (v 0) (v 1) ∧
      ¬ Pth (under G {v 3}) (v 0) (v 1) ∧ r (v 2) < r (v 3)) :
    C.Holds G v := by
  have ta : v 0 ≠ v 2 := hv.ne (by decide)
  have tb : v 0 ≠ v 3 := hv.ne (by decide)
  have ty : v 0 ≠ v 1 := hv.ne (by decide)
  have ab : v 2 ≠ v 3 := hv.ne (by decide)
  have ay : v 2 ≠ v 1 := hv.ne (by decide)
  have byn : v 3 ≠ v 1 := hv.ne (by decide)
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  by_cases h : Pth G (v 0) (v 1)
  · right
    obtain ⟨ca,cb,hab⟩ := hc h
    obtain ⟨pa,qa⟩ := (h.cut (v 2)).resolve_left ca
    obtain ⟨pb,qb⟩ := (h.cut (v 3)).resolve_left cb
    have pab : Pth G (v 2) (v 3) := by
      rcases qa.cut (v 3) with e|e
      · exact (cb ((pa.clear (fun z => (not_le.mpr hab) (z.le hr))).cat e)).elim
      exact e.1
    have hta := pa.lt hr ta
    have htb := pb.lt hr tb
    have p1 := lineClear pab hr hta
    have p2 := lineClear qb hr htb
    have h1 : ¬ Fork (under G {v 0}) (v 0) (v 2) := by
      intro f
      apply ty
      apply Pth.src
      apply hf _ (subU _ _) f
      · left; rw [show under (under G {v 0}) {v 0} = under G {v 0} by
          funext x; ext z; simp [under]]
        exact ⟨_,.id,p1⟩
      · left; rw [show under (under G {v 0}) {v 0} = under G {v 0} by
          funext x; ext z; simp [under]]
        exact ⟨_,.id,p2⟩
    have rr : Ranked (under G {v 0}) r := fun _ _ e => hr _ _ (subU _ _ _ e)
    have h2 : ¬ Link (under G {v 2}) (v 0) (v 2) (v 3) := by
      intro f
      apply ca (hf _ (subU _ _) ⟨_,.id,pa.toEnd hr⟩ f ?_)
      left
      rw [swapU]
      exact ⟨_,.id,lineClear p2 rr hab⟩
    have path : Pth (under (under G {v 3}) {v 0}) (v 2) (v 3) := by
      rw [swapU]; exact p1.toEnd rr
    have h3 : ¬ Link (under G {v 3}) (v 0) (v 3) (v 1) := by
      intro f
      exact cb (hf _ (subU _ _) ⟨_,.id,pa.clear (fun z => (not_le.mpr hab) (z.le hr))⟩
        (.inl ⟨_,.id,path⟩) f)
    exact ⟨fun e => ca ((ancOne e).underOf ta).1,sep0 h1,
      sep1 ta.symm ty.symm ay (noShortcut hr pab hta hab h1 h2 h3),
      sep2 ta.symm ty.symm ay byn.symm path h3⟩
  · left
    refine ⟨fun e => h (ancOne e),?_⟩
    by_cases f : Fork G (v 0) (v 2)
    · right
      by_cases g : Link G (v 0) (v 2) (v 3)
      · exact .inr (sep1 tb.symm ty.symm byn (fun e => h (hf G (fun _ => Subset.rfl) f g e)))
      exact .inl (sep1 ta.symm tb.symm ab g)
    exact .inl (sep0 f)

-- Binary models use sign +1 for the value 0. We evaluate the formula and
-- intervention at the all-zero assignment, which validity must cover.
abbrev Bit := Fin 2
abbrev Row (n : ℕ) := Fin n → Bit
def sg (u : Bit) : ℝ := if u = 0 then 1 else -1
@[simp] theorem sg0 : sg 0 = 1 := by simp [sg]
@[simp] theorem sg1 : sg 1 = -1 := by simp [sg]
theorem bitCases (u : Bit) : u = 0 ∨ u = 1 := by revert u; decide
@[simp] theorem sg_sq (u : Bit) : sg u * sg u = 1 := by
  rcases bitCases u with rfl|rfl <;> simp
def zeroRow : Row n := fun _ => 0
def revB (u : Bit) : Bit := if u = 0 then 1 else 0
def revR (x : Row n) : Row n := fun i => revB (x i)
@[simp] theorem revsg (x : Row n) (i : Fin n) : sg (revR x i) = -sg (x i) := by
  unfold revR revB
  rcases bitCases (x i) with h|h <;> simp [h]

abbrev BM (G : Graph (Fin n)) := Model G (fun _ => Bit)
def E (P : Row n → ℝ) (f : Row n → ℝ) := ∑ x, P x * f x
def co (P : Row n → ℝ) (i j : Fin n) := E P (fun x => sg (x i) * sg (x j))
def res (P : Row n → ℝ) (t i j : Fin n) := co P i j - co P t i * co P t j
def resp (M : BM G) (t y : Fin n) := E (M.doJoint {t} zeroRow) (fun x => sg (x y))

theorem co_sym (P : Row n → ℝ) (i j : Fin n) : co P i j = co P j i := by
  unfold co; congr 1; funext x; ring

theorem total (M : BM G) (hr : Ranked G r) : ∑ x, M.joint x = 1 := by
  rw [← M.doJoint_empty zeroRow,M.sum_doJoint ⟨_,hr⟩]

theorem diagonal (M : BM G) (hr : Ranked G r) (i : Fin n) :
    co M.joint i i = 1 := by simp [co,E,total M hr]

theorem massPos (M : BM G) (S : Finset (Fin n)) (x : Row n) :
    0 < marg M.joint S x := by
  rw [← M.doJoint_empty x]
  apply M.marg_doJoint_pos

-- Eliminate the last vertex until we reach the variable whose conditional
-- mean is being evaluated.
def law (K : Fin n → Row n → Bit → ℝ) (x : Row n) := ∏ i, K i x (x i)

theorem regression (hr : Ranked G r) (K : Fin n → Row n → Bit → ℝ)
    (loc : ∀ i x z, (∀ j ∈ G i, x j = z j) → K i x = K i z)
    (norm : ∀ i x, ∑ u, K i x u = 1)
    (i : Fin n) (f : Row n → ℝ)
    (hf : ∀ m, r i ≤ r m → ∀ x u, f (Function.update x m u) = f x) :
    E (law K) (fun x => sg (x i) * f x) =
    E (law K) (fun x => (∑ u, K i x u * sg u) * f x) := by
  let d := fun x : Row n => (sg (x i) - ∑ u, K i x u * sg u) * f x
  have key (U : Finset (Fin n)) (hi : i ∈ U) :
      ∑ x ∈ off U zeroRow, (∏ j ∈ U, K j x (x j)) * d x = 0 := by
    induction U using Finset.strongInduction with
    | H U ih =>
      obtain ⟨m,hm,hmax⟩ := U.exists_max_image r ⟨i,hi⟩
      have localK (j) (hj : j ∈ U) (x : Row n) (u : Bit) :
          K j (Function.update x m u) = K j x := by
        apply loc
        intro v hv
        exact Function.update_of_ne (fun h : v = m => (not_lt.mpr (hmax _ hj))
          (h ▸ hr _ _ hv : r m < r j)) _ _
      let S := U.erase m
      have hs : m ∉ S := notMem_erase _ _
      have stable (x : Row n) (u : Bit) :
          (∏ j ∈ S, K j (Function.update x m u) (Function.update x m u j)) =
          ∏ j ∈ S, K j x (x j) := by
        refine prod_congr rfl fun j hj => ?_
        rw [localK _ (mem_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
      rw [← insert_erase hm, sum_off_insert hs]
      change (∑ x ∈ off S zeroRow, ∑ u : Bit, (∏ j ∈ insert m S, K j (Function.update x m u) (Function.update x m u j)) * d (Function.update x m u)) = 0
      simp only [prod_insert hs,Function.update_self,localK _ hm,stable]
      by_cases e : i = m
      · subst m
        apply sum_eq_zero
        intro x _
        simp only [d, Function.update_self, localK _ hi, hf _ le_rfl, Fin.sum_univ_two]
        have H := norm i x
        rw [Fin.sum_univ_two] at H
        rw [show K i x 1 = 1 - K i x 0 by linarith]
        ring
      · rw [← ih S (erase_ssubset hm) (mem_erase.mpr ⟨e,hi⟩)]
        apply sum_congr rfl
        intro x _
        simp only [d,Function.update_of_ne e,localK _ hi,hf _ (hmax i hi),
          ← sum_mul,norm,one_mul]
  have e := key univ (mem_univ _)
  have o : off univ (zeroRow : Row n) = univ := by ext; simp [off]
  rw [o] at e
  apply sub_eq_zero.mp
  unfold E law
  rw [← sum_sub_distrib, ← e]
  exact sum_congr rfl fun x _ => by dsimp [d]; ring

def fixedK (M : BM G) (t : Fin n) (i : Fin n) (x : Row n) (u : Bit) :=
  if i = t then (if u = 0 then (1:ℝ) else 0) else M.cpt i x u

theorem fixedLaw (M : BM G) (t : Fin n) : law (fixedK M t) = M.doJoint {t} zeroRow := by
  funext x
  unfold law
  rw [← prod_erase_mul _ _ (mem_univ t)]
  have h : (∏ i ∈ univ.erase t, fixedK M t i x (x i)) =
      ∏ i ∈ univ \ {t}, M.cpt i x (x i) := by
    rw [sdiff_singleton_eq_erase]
    exact prod_congr rfl fun i hi => by simp [fixedK,ne_of_mem_erase hi]
  rw [h]
  by_cases e : x t = 0 <;> simp [Model.doJoint, fixedK, zeroRow,e]

theorem earlier (hr : Ranked G r) (M : BM G) (h : r j < r i) :
    co M.joint i j = E M.joint (fun x => (∑ u, M.cpt i x u * sg u) * sg (x j)) := by
  have V := regression hr M.cpt M.local_ M.norm i
  have aux (m) (hm : r i ≤ r m) (x : Row n) (u : Bit) :
      sg (Function.update x m u j) = sg (x j) := by
    by_cases e : j = m
    · subst m
      exact False.elim (not_le.mpr h hm)
    rw [Function.update_of_ne e]
  exact V (fun x => sg (x j)) aux

theorem doReg (hr : Ranked G r) (M : BM G) (t i : Fin n) :
    resp M t i = E (M.doJoint {t} zeroRow) (fun x => ∑ u, fixedK M t i x u * sg u) := by
  have h := regression hr (fixedK M t) (by
    intro j x z e
    funext u
    simp only [fixedK,M.local_ _ _ _ e]) (by
    intro j x
    by_cases e : j = t
    · simp [fixedK,e]
    · simpa only [fixedK, ite_eq_right e] using M.norm j x)
      i (fun _ => 1) (by intros; rfl)
  simp only [fixedLaw,mul_one] at h
  exact h

-- The conditional expectation of each sign is a weighted sum of parent
-- signs. Keeping each row sum below one gives strictly positive tables.
structure Lin (G : Graph (Fin n)) where
  w : Fin n → Fin n → ℝ
  nn : ∀ i, ∀ j ∈ G i, 0 ≤ w i j
  small : ∀ i, ∑ j ∈ G i, w i j < 1

namespace Lin
variable (L : Lin G)
def mu (i : Fin n) (x : Row n) := ∑ j ∈ G i, L.w i j * sg (x j)
def mdl : BM G where
  cpt i x u := (1 + sg u * L.mu i x)/2
  local_ i x z e := by
    have hh : L.mu i x = L.mu i z := sum_congr rfl fun j hj => by rw [e _ hj]
    rw [hh]
  pos i x u := by
    have h : |L.mu i x| < 1 := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      convert L.small i using 1
      apply sum_congr rfl
      intro j hj
      rw [abs_mul,abs_of_nonneg (L.nn i j hj)]
      rcases bitCases (x j) with e|e <;> simp [e]
    obtain ⟨ha,hb⟩ := abs_lt.mp h
    rcases bitCases u with rfl|rfl <;> simp only [sg0,sg1] <;> linarith
  norm i x := by rw [Fin.sum_univ_two,sg0,sg1]; ring

theorem mean (i : Fin n) (x : Row n) : ∑ u, L.mdl.cpt i x u * sg u = L.mu i x := by
  simp only [Fin.sum_univ_two,mdl,sg0,sg1]; ring

theorem symm (x : Row n) : L.mdl.joint (revR x) = L.mdl.joint x := by
  apply prod_congr rfl
  intro i _
  have e : L.mu i (revR x) = -L.mu i x := by simp [mu,sum_neg_distrib]
  simp [mdl,e]

theorem recCo (hr : Ranked G r) (h : r j < r i) :
    co L.mdl.joint i j = ∑ u ∈ G i, L.w i u * co L.mdl.joint u j := by
  rw [earlier hr _ h]
  simp only [L.mean, mu, co,E,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem recDo (hr : Ranked G r) (h : i ≠ t) :
    resp L.mdl t i = ∑ u ∈ G i, L.w i u * resp L.mdl t u := by
  rw [doReg hr]
  simp only [fixedK,ite_eq_right h,L.mean,mu,resp,E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem atDo (hr : Ranked G r) (t : Fin n) : resp L.mdl t t = 1 := by
  rw [doReg hr]
  simp [fixedK,E,Model.sum_doJoint _ ⟨_,hr⟩]

theorem noDo (hr : Ranked G r) (h : ¬ Pth G t i) : resp L.mdl t i = 0 := by
  suffices ∀ m, ∀ j, r j < m → ¬ Pth G t j → resp L.mdl t j = 0 from this _ i (Nat.lt_succ_self _) h
  intro m
  induction m with
  | zero => intro j e; omega
  | succ m ih =>
    intro j e q
    rw [L.recDo hr (show j ≠ t from by rintro rfl; exact q .id)]
    exact sum_eq_zero fun u hu => by
      rw [ih u (lt_of_lt_of_le (hr _ _ hu) (Nat.le_of_lt_succ e)) (fun f => q (f.snoc hu)),mul_zero]

def full (G : Graph (Fin n)) : Lin G where
  w i _ := 1 / ((G i).card + 2 : ℝ)
  nn i j _ := (div_pos one_pos (by have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _; linarith)).le
  small i := by
    have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by linarith : (0:ℝ) < (G i).card + 2)]
    linarith

theorem pos (G : Graph (Fin n)) (i j : Fin n) : 0 < (full G).w i j :=
  div_pos one_pos (by have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _; linarith)

def lift (s : G.Sub H) : Lin H where
  w i j := if j ∈ G i then L.w i j else 0
  nn i j _ := by split; exact L.nn _ _ ‹_›; exact le_rfl
  small i := by
    rw [← sum_filter,show (H i).filter (· ∈ G i) = G i by ext z; simp only [mem_filter]; exact
      ⟨And.right,fun h => ⟨s i h,h⟩⟩]
    exact L.small _

theorem liftLaw (s : G.Sub H) : (L.lift s).mdl.joint = L.mdl.joint := by
  funext x
  apply prod_congr rfl
  intro i _
  have e : (L.lift s).mu i x = L.mu i x := by
    simp only [mu,lift,ite_mul,zero_mul,← sum_filter]
    rw [show (H i).filter (· ∈ G i) = G i by ext z; simp only [mem_filter]; exact
      ⟨And.right,fun h => ⟨s i h,h⟩⟩]
  simp [mdl,e]

end Lin

-- Global sign reversal cancels all odd moments. Margins on at most three
-- variables therefore depend only on the pairwise correlations.
def Sym (P : Row n → ℝ) := (∀ x, P (revR x) = P x) ∧ ∑ x, P x = 1
def hit (u v : Bit) : ℝ := if u = v then 1 else 0

theorem hit_eq (u v : Bit) : hit u v = (1 + sg u * sg v)/2 := by
  rcases bitCases u with rfl|rfl <;> rcases bitCases v with rfl|rfl <;>
    norm_num [hit]

variable {P : Row n → ℝ}
theorem paired (h : Sym P) (S : Finset (Fin n)) (z : Row n) (f : Row n → ℝ)
    (e : ∀ x, f x = if ∀ i ∈ S, x i = z i then 1 else 0) :
    marg P S z = ∑ x, P x * ((f x + f (revR x))/2) := by
  have inv (x : Row n) : revR (revR x) = x := by
    funext i
    change revB (revB (x i)) = x i
    rcases bitCases (x i) with g|g <;> simp [g,revB]
  have w : ∑ x, P x * f (revR x) = ∑ x, P x * f x :=
    Fintype.sum_equiv (⟨revR,revR,inv,inv⟩ : Row n ≃ Row n) _ _ (fun x => by
      change P x * f (revR x) = P (revR x) * f (revR x)
      rw [h.1])
  rw [show marg P S z = ∑ x, P x * f x by simp [marg,e,sum_filter]]
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,w]
  ring

theorem m1 (h : Sym P) (i : Fin n) (z : Row n) : marg P {i} z = 1/2 := by
  rw [paired h _ _ (fun x => hit (x i) (z i)) (by simp [hit])]
  simp only [hit_eq,revsg,neg_mul,← sub_eq_add_neg]
  have e (a : ℝ) : ((1+a)/2+(1-a)/2)/2=1/2 := by ring
  simp only [e,← sum_mul,h.2,one_mul]

theorem m2 (h : Sym P) (i j : Fin n) (z : Row n) :
    marg P {i,j} z = (1 + sg (z i) * sg (z j) * co P i j)/4 := by
  rw [paired h _ _ (fun x => hit (x i) (z i)*hit (x j) (z j)) (by
    intro x; by_cases e : x i = z i <;> simp [hit,e])]
  unfold co E
  rw [← h.2, mul_sum]
  rw [← sum_add_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by simp only [hit_eq,revsg]; ring

theorem m3 (h : Sym P) (i j k : Fin n) (z : Row n) :
    marg P {i,j,k} z = (1 + sg (z j) * sg (z k) * co P j k +
      sg (z i) * (sg (z j) * co P j i + sg (z k) * co P k i))/8 := by
  rw [paired h _ _ (fun x => hit (x i) (z i)*hit (x j) (z j)*hit (x k) (z k)) (by
    intro x; by_cases e : x i = z i <;> by_cases f : x j = z j <;> simp [hit,e,f])]
  unfold co E
  conv_rhs => rw [← h.2]; simp only [mul_sum,← sum_add_distrib,sum_div]
  exact sum_congr rfl fun _ _ => by simp only [hit_eq,revsg]; ring

theorem coBounds (M : BM G) (h : Sym M.joint) (ne : i ≠ j) :
    -1 < co M.joint i j ∧ co M.joint i j < 1 := by
  have u := massPos M {i,j} zeroRow
  have v := massPos M {i,j} (Function.update zeroRow j 1)
  rw [m2 h] at u v
  simp only [Function.update_of_ne ne, Function.update_self, zeroRow, sg0, sg1] at u v
  constructor <;> linarith

def den (P : Row n → ℝ) (t i : Fin n) := 1 - co P t i ^ 2
def sl (P : Row n → ℝ) (t i j : Fin n) := res P t i j / den P t i
def ic (P : Row n → ℝ) (t i j : Fin n) := co P t j - co P t i * sl P t i j

theorem denPos (M : BM G) (h : Sym M.joint) (ne : t ≠ i) :
    0 < den M.joint t i := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one _).mpr
      (abs_lt.mpr (coBounds M h ne)))

theorem slEq (M : BM G) (h : Sym M.joint) (ne : t ≠ i) (j : Fin n) :
    sl M.joint t i j * den M.joint t i = res M.joint t i j :=
  div_mul_cancel₀ _ (denPos _ h ne).ne'

theorem cond0 (h : Sym P) (t : Fin n) (z : Row n) : cond P {t} ∅ z = 1/2 := by
  simp [cond,marg_empty,h.2,m1 h]

theorem cond1 (h : Sym P) (t i : Fin n) (z : Row n) :
    cond P {i} {t} z = (1 + sg (z i) * (sg (z t) * co P t i))/2 := by
  rw [cond,← Finset.insert_eq,m2 h,m1 h,co_sym P i t]
  ring

theorem cond2 (M : BM G) (h : Sym M.joint) (ne : t ≠ i) (j : Fin n) (z : Row n) :
    cond M.joint {j} {t,i} z =
    (1 + sg (z j) * (sg (z t) * ic M.joint t i j + sg (z i) * sl M.joint t i j))/2 := by
  rw [cond,← Finset.insert_eq,div_eq_iff (massPos _ _ _).ne',m3 h,m2 h]
  have e := slEq M h ne j
  unfold den res at e
  unfold ic
  have alg (a b d x y w s : ℝ) (ea : a*a = 1) (eb : b*b = 1)
      (es : s * (1 - x^2) = w - x*y) :
      (1+a*b*x+d*(a*y+b*w))/8 =
      (1+d*(a*(y-x*s)+b*s))/2*((1+a*b*x)/4) := by
    have A := congrArg (fun z => z * (d*b*x*(y-x*s))) ea
    have B := congrArg (fun z => z * (d*a*x*s)) eb
    have S := congrArg (fun z => z * (d*b)) es
    linarith only [A,B,S]
  exact alg _ _ _ _ _ _ _ (sg_sq _) (sg_sq _) e

theorem sumBits (p u v w z : ℝ) :
    (∑ b : Bit, ∑ a : Bit, (1+sg a*(sg 0*p))/2 *
      ∑ t : Bit, (1+sg b*(sg t*u+sg a*v))/2 *
        (1/2*((1+sg 0*(sg t*w+sg b*z))/2))) = (1+p*v*z)/2 := by
  simp only [Fin.sum_univ_two,sg0,sg1]
  ring

theorem shapeEval (M : BM G) (h : Sym M.joint) (hta : t ≠ a) (htb : t ≠ b)
    (hty : t ≠ y) (hay : a ≠ y) (hby : b ≠ y) (hab : a ≠ b) :
    Formula.eval M.joint
      (.sum {a,b} (.mul (.prob a {t}) (.sum {t} (.mul (.prob b {t,a})
        (.mul (.prob t ∅) (.prob y {t,b})))))) zeroRow =
      (1+co M.joint t a*sl M.joint t a b*sl M.joint t b y)/2 := by
  rw [Formula.eval_sum]
  change ∑ z ∈ off (insert a {b}) zeroRow, _ = _
  rw [sum_off_insert (by simpa : a ∉ ({b} : Finset _)),
    ← insert_empty_eq b, sum_off_insert (notMem_empty b),off_empty,sum_singleton]
  have off1 (x : Row n) (f : Formula (Fin n)) :
      (Formula.sum {t} f).eval M.joint x =
      ∑ u : Bit, f.eval M.joint (Function.update x t u) := by
    change ∑ z ∈ off {t} x, f.eval M.joint z = _
    rw [← insert_empty_eq t,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  simp only [insert_empty_eq,Formula.eval_mul,Formula.eval_prob,off1,cond0 h,cond1 h,
    cond2 M h hta,cond2 M h htb]
  simp only [Function.update_self,Function.update_of_ne hta,Function.update_of_ne hta.symm,
    Function.update_of_ne htb,Function.update_of_ne htb.symm,Function.update_of_ne hab.symm,
    Function.update_of_ne hty.symm,Function.update_of_ne hay.symm,Function.update_of_ne hby.symm]
  exact sumBits _ _ _ _ _

theorem effectSign (M : BM G) (hr : Ranked G r) (t y : Fin n) :
    resp M t y = 2*M.effect t y zeroRow - 1 := by
  let f := M.doJoint {t} zeroRow
  have h : ∑ x, f x = 1 := M.sum_doJoint ⟨_,hr⟩ _ _
  change (∑ x, f x * sg (x y)) = 2 * marg f {y} zeroRow - 1
  rw [marg,sum_filter,mul_sum,← h,← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases bitCases (x y) with e|e <;> simp [e,zeroRow]
  ring

-- After summing over the copy of T, only the two slopes and the initial
-- correlation remain in the expectation of the outcome sign.
def Identity (G : Graph (Fin n)) (t a b y : Fin n) : Prop :=
  ∀ L : Lin G, resp L.mdl t y =
    co L.mdl.joint t a * sl L.mdl.joint t a b * sl L.mdl.joint t b y

theorem formulaId {v : Fin 4 → Fin n} (hv : Function.Injective v) (hr : Ranked G r)
    (val : Formula.ValidAll G (F.map v) (v 0) (v 1)) :
    Identity G (v 0) (v 2) (v 3) (v 1) := by
  intro L
  have e := val (fun _ => 2) L.mdl zeroRow
  simp only [F, Formula.map, image_insert, image_empty,image_singleton] at e
  have h : Sym L.mdl.joint := ⟨L.symm,total _ hr⟩
  have E1 := shapeEval L.mdl h (t := v 0) (a := v 2) (b := v 3) (y := v 1)
    (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
    (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide))
  rw [effectSign _ hr, ← e, E1]
  ring

-- Along a segment of tables each moment is polynomial. Use divided
-- differences to obtain a common parameter where all factors are nonzero.
def Deg : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | m+1, f => ∀ a, ∃ g, Deg m g ∧ ∀ x, f x = f a + (x-a)*g x

def Poly (f : ℝ → ℝ) := ∃ m, Deg m f

variable {f g : ℝ → ℝ} {m q : ℕ}

theorem Deg.raise (h : Deg m f) : Deg (m+1) f := by
  induction m generalizing f with
  | zero =>
    intro a
    exact ⟨fun _ => 0,fun _ _ => rfl, fun x => by simp; exact h x a⟩
  | succ m ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

theorem Deg.up (h : Deg m f) (e : m ≤ q) : Deg q f := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.raise

theorem Deg.plus (h : Deg m f) (k : Deg m g) : Deg m (fun x => f x + g x) := by
  induction m generalizing f g with
  | zero => intro x y; dsimp only; rw [h x y,k x y]
  | succ m ih =>
    intro a
    obtain ⟨u,hu,e⟩ := h a
    obtain ⟨v,hv,d⟩ := k a
    refine ⟨_,ih hu hv,fun x => ?_⟩
    dsimp only; rw [e x,d x]; ring

theorem Deg.timesC (h : Deg m f) (c : ℝ) : Deg m (fun x => c*f x) := by
  induction m generalizing f with
  | zero => intro x y; dsimp only; rw [h x y]
  | succ m ih =>
    intro a
    obtain ⟨u,hu,e⟩ := h a
    refine ⟨_,ih hu,fun x => ?_⟩
    dsimp only; rw [e x]; ring

theorem Deg.times (h : Deg m f) (k : Deg q g) :
    Deg (m+q) (fun x => f x * g x) := by
  induction m generalizing f with
  | zero =>
    rw [Nat.zero_add]
    exact (show (fun x => f x * g x) = (fun x => f 0 * g x) by
      funext x; rw [h x 0]) ▸ k.timesC (f 0)
  | succ m ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨u,hu,e⟩ := h a
    obtain ⟨v,hv,d⟩ := k.raise a
    refine ⟨_,(ih hu).plus ((hv.timesC (f a)).up (Nat.le_add_left _ _)),fun x => ?_⟩
    dsimp only; rw [e x,d x]; ring

theorem Poly.const (c : ℝ) : Poly (fun _ => c) := ⟨0,fun _ _ => rfl⟩
theorem Poly.var : Poly (fun x => x) :=
  ⟨1,fun a => ⟨fun _ => 1,fun _ _ => rfl,fun x => by ring⟩⟩

theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨q,hq⟩ := k
  exact ⟨m+q,(hm.up (Nat.le_add_right _ _)).plus (hq.up (Nat.le_add_left _ _))⟩

theorem Poly.mul (h : Poly f) (k : Poly g) : Poly (fun x => f x * g x) :=
  let ⟨_,hm⟩ := h
  let ⟨_,hq⟩ := k
  ⟨_,hm.times hq⟩

theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.add ((Poly.const (-1)).mul k)

theorem Poly.sum {α : Type} (S : Finset α) (w : ℝ → α → ℝ)
    (h : ∀ i, Poly (fun x => w x i)) : Poly (fun x => ∑ i ∈ S, w x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Poly.const 0
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Poly.prod {α : Type} (S : Finset α) (w : ℝ → α → ℝ)
    (h : ∀ i, Poly (fun x => w x i)) : Poly (fun x => ∏ i ∈ S, w x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Poly.const 1
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem Poly.away (h : Poly f) (b : ℝ) (hb : f b ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 0 < x → x < c → f x ≠ 0 := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing f with
  | zero => exact ⟨1,one_pos,fun x _ _ => by rw [hm x b]; exact hb⟩
  | succ m ih =>
    by_cases a : ∃ z, 0 < z ∧ f z = 0
    · obtain ⟨z,hz,hf⟩ := a
      obtain ⟨g,hg,e⟩ := hm z
      have hk : g b ≠ 0 := fun k => hb (by rw [e b,hf,k]; ring)
      obtain ⟨c,hc,d⟩ := ih hk hg
      refine ⟨min z c,lt_min hz hc,fun x hx hxc => ?_⟩
      rw [e,hf,zero_add]
      obtain ⟨h1,h2⟩ := lt_min_iff.mp hxc
      exact mul_ne_zero (sub_ne_zero.mpr h1.ne) (d _ hx h2)
    exact ⟨1,one_pos,fun x hx _ e => a ⟨x,hx,e⟩⟩

def blend (A B : Lin G) (s : ℝ) (x : Row n) :=
  ∏ i, ((1-s)*A.mdl.cpt i x (x i) + s*B.mdl.cpt i x (x i))

theorem blendPoly (A B : Lin G) (x : Row n) : Poly (fun s => blend A B s x) := by
  unfold blend
  apply Poly.prod
  intro i
  exact (((Poly.const 1).sub Poly.var).mul (Poly.const _)).add (Poly.var.mul (Poly.const _))

theorem blendModel (A B : Lin G) (s : ℝ) (hs : 0 < s) (hl : s < 1) :
    ∃ L : Lin G, L.mdl.joint = blend A B s := by
  let L : Lin G := {
    w := fun i j => (1-s)*A.w i j + s*B.w i j
    nn := fun i j e => add_nonneg (mul_nonneg (sub_nonneg.mpr hl.le) (A.nn i j e))
      (mul_nonneg hs.le (B.nn i j e))
    small := by
      intro i
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      linarith [mul_lt_mul_of_pos_left (A.small i) (sub_pos.mpr hl),
        mul_lt_mul_of_pos_left (B.small i) hs] }
  refine ⟨L,?_⟩
  funext x
  apply prod_congr rfl
  intro i _
  have eq : L.mu i x = (1-s)*A.mu i x + s*B.mu i x := by
    simp only [Lin.mu,L,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  simp only [Lin.mdl,eq]
  ring

def Regular (G : Graph (Fin n)) (u : (Row n → ℝ) → ℝ) :=
  ∀ A B : Lin G, Poly (fun s => u (blend A B s))

theorem regCo (G : Graph (Fin n)) (i j : Fin n) : Regular G (fun P => co P i j) := by
  intro A B
  unfold co E
  apply Poly.sum
  exact fun x => (blendPoly A B x).mul (Poly.const _)

theorem regRes (G : Graph (Fin n)) (t i j : Fin n) : Regular G (fun P => res P t i j) :=
  fun A B => (regCo G i j A B).sub ((regCo G t i A B).mul (regCo G t j A B))

def Realized (G : Graph (Fin n)) (u : (Row n → ℝ) → ℝ) :=
  ∃ A : Lin G, u A.mdl.joint ≠ 0

theorem together {u v : (Row n → ℝ) → ℝ} (hu : Regular G u) (hv : Regular G v)
    (a : Realized G u) (b : Realized G v) : Realized G (fun P => u P * v P) := by
  obtain ⟨A,ha⟩ := a
  obtain ⟨B,hb⟩ := b
  have z : blend A B 0 = A.mdl.joint := by funext x; simp [blend,Model.joint]
  have o : blend A B 1 = B.mdl.joint := by funext x; simp [blend,Model.joint]
  obtain ⟨c,hc,ec⟩ := (hu A B).away 0 (by rw [z]; exact ha)
  obtain ⟨d,hd,ed⟩ := (hv A B).away 1 (by rw [o]; exact hb)
  let s := min (min c d) 1 / 2
  have hs : 0 < s := half_pos (lt_min (lt_min hc hd) one_pos)
  have he : s < min (min c d) 1 := half_lt_self (lt_min (lt_min hc hd) one_pos)
  obtain ⟨hcd,h1⟩ := lt_min_iff.mp he
  obtain ⟨L,e⟩ := blendModel A B s hs h1
  refine ⟨L,?_⟩
  rw [e]
  exact mul_ne_zero (ec s hs (lt_min_iff.mp hcd).1) (ed s hs (lt_min_iff.mp hcd).2)

theorem ordered (h : Acyclic G) : ∃ r, Ranked G r ∧ Function.Injective r := by
  obtain ⟨f,hf⟩ := h
  let r := fun i => f i * n + i.val
  have e {i j} (h : f i < f j) : r i < r j := by
    have hm := Nat.mul_le_mul_right n h
    rw [Nat.succ_mul] at hm
    dsimp [r]
    omega
  refine ⟨r,fun i j hj => e (hf i j hj),?_⟩
  intro i j he
  rcases lt_trichotomy (f i) (f j) with h|h|h
  · exact ((e h).ne he).elim
  · dsimp [r] at he
    rw [h] at he
    exact Fin.ext (Nat.add_left_cancel he)
  exact ((e h).ne he.symm).elim

theorem Ranked.sub (hr : Ranked G r) (s : H.Sub G) : Ranked H r :=
  fun _ _ h => hr _ _ (s _ h)

theorem forkPrev (hr : Ranked G r) (h : r j < r i) (f : Fork G i j) :
    ∃ u ∈ G i, Fork G u j := by
  obtain ⟨u,p,q⟩ := f
  cases p with
  | id => exact (not_le.mpr h (q.le hr)).elim
  | snoc d e => exact ⟨_,e,_,d,q⟩

abbrev allP (G : Graph (Fin n)) := (Lin.full G).mdl.joint
-- With strictly positive weights on every edge, the correlation recursion
-- gives positive correlation exactly for pairs with a common ancestor.
def CorrFork (G : Graph (Fin n)) (i j : Fin n) :=
  0 ≤ co (allP G) i j ∧ (0 < co (allP G) i j ↔ Fork G i j)

theorem corrForkStep (hr : Ranked G r) (e : r j < r i)
    (ih : ∀ u ∈ G i, CorrFork G u j) : CorrFork G i j := by
  unfold CorrFork allP
  rw [(Lin.full G).recCo hr e]
  have nn (u) (hu : u ∈ G i) := mul_nonneg (Lin.pos G i u).le (ih u hu).1
  refine ⟨sum_nonneg nn,?_,?_⟩
  · intro h
    by_contra hf
    apply h.ne'
    apply sum_eq_zero
    intro u hu
    have he : ¬ 0 < co (allP G) u j := fun g =>
      hf (((ih u hu).2.mp g).flip.push (Pth.id.snoc hu)).flip
    rw [le_antisymm (not_lt.mp he) (ih u hu).1,mul_zero]
  · intro f
    obtain ⟨u,hu,p⟩ := forkPrev hr e f
    exact sum_pos' nn ⟨u,hu,mul_pos (Lin.pos _ _ _) ((ih u hu).2.mpr p)⟩

theorem corrFork (hr : Ranked G r) (inj : Function.Injective r) (i j : Fin n) :
    CorrFork G i j := by
  suffices ∀ m, ∀ u v, r u + r v < m → CorrFork G u v from this _ i j (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro _ _ h; omega
  | succ m ih =>
    intro u v h
    rcases lt_trichotomy (r v) (r u) with e|e|e
    · exact corrForkStep hr e fun w hw => ih w v (by have := hr _ _ hw; omega)
    · have := inj e
      subst v
      unfold CorrFork allP
      rw [diagonal _ hr]
      exact ⟨zero_le_one,fun _ => ⟨_,.id,.id⟩,fun _ => one_pos⟩
    · have q := corrForkStep hr e fun w hw => ih w u (by have := hr _ _ hw; omega)
      unfold CorrFork
      rw [co_sym]
      exact ⟨q.1,fun x => (q.2.mp x).flip,fun x => q.2.mpr x.flip⟩

theorem coZero (hr : Ranked G r) (inj : Function.Injective r) (h : ¬ Fork G i j) :
    co (allP G) i j = 0 :=
  le_antisymm (not_lt.mp (fun e => h ((corrFork hr inj i j).2.mp e))) (corrFork hr inj i j).1

theorem coPos (hr : Ranked G r) (inj : Function.Injective r) (h : Fork G i j) :
    0 < co (allP G) i j := (corrFork hr inj i j).2.mpr h

def iso (G : Graph (Fin n)) (i : Fin n) := bar (under G {i}) {i}
theorem subI (G : Graph (Fin n)) (i : Fin n) : (iso G i).Sub G :=
  fun _ _ e => subU _ _ _ (subB _ _ _ e)

theorem isolated (ne : i ≠ j) : ¬ Fork (iso G i) i j := by
  rintro ⟨k,p,q⟩
  have e : k = i := by
    cases p with
    | id => rfl
    | snoc _ e => simp [iso,bar] at e
  subst k
  exact ne (q.sub (subB _ _)).src

-- To witness a nonzero residual covariance, isolate T if a fork avoids T.
-- Otherwise make T a sink. The marginal covariance then vanishes and
-- both correlations with T are positive.
theorem realizeRes (hr : Ranked G r) (inj : Function.Injective r)
    (hi : t ≠ i) (hj : t ≠ j) (h : Link G t i j) :
    Realized G (fun P => res P t i j) := by
  by_cases f : Fork (under G {t}) i j
  · obtain ⟨u,p,q⟩ := f
    have rr := hr.sub (subI G t)
    have e : under (under G {t}) {t} = under G {t} := by
      funext x; ext z; simp [under]
    have ff : Fork (iso G t) i j := by
      refine ⟨u,Pth.barOf ?_ hi.symm,Pth.barOf ?_ hj.symm⟩
      · rwa [e]
      · rwa [e]
    refine ⟨(Lin.full (iso G t)).lift (subI G t),?_⟩
    rw [Lin.liftLaw]
    change res (allP (iso G t)) t i j ≠ 0
    rw [res,coZero rr inj (isolated hi),zero_mul,sub_zero]
    exact (coPos rr inj ff).ne'
  · obtain ⟨p,q⟩ := h.resolve_left f
    have rr := hr.sub (subU G t)
    refine ⟨(Lin.full (under G {t})).lift (subU G t),?_⟩
    rw [Lin.liftLaw]
    change res (allP (under G {t})) t i j ≠ 0
    rw [res,coZero rr inj f,zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (coPos rr inj p.flip).ne' (coPos rr inj q.flip).ne')

def AllId (G : Graph (Fin n)) (t a b y : Fin n) :=
  ∀ H, Graph.Sub H G → Identity H t a b y

theorem forcePaths (hr : Ranked G r) (inj : Function.Injective r)
    (ha : t ≠ a) (hb : t ≠ b) (hy : t ≠ y)
    (val : AllId G t a b y) : Forces G t a b y := by
  intro H s f p q
  have rr := hr.sub s
  have w1 : Realized H (fun P => co P t a) := ⟨Lin.full H,(coPos rr inj f).ne'⟩
  have w2 := realizeRes rr inj ha hb p
  have w3 := realizeRes rr inj hb hy q
  obtain ⟨L,e⟩ := together (fun A B => (regCo H t a A B).mul (regRes H t a b A B))
    (regRes H t b y) (together (regCo H t a) (regRes H t a b) w1 w2) w3
  have sy : Sym L.mdl.joint := ⟨L.symm,total _ rr⟩
  by_contra h
  have eq := val H s L
  rw [L.noDo rr h] at eq
  simp only [ne_eq,mul_eq_zero,not_or] at e
  exact mul_ne_zero (mul_ne_zero e.1.1 (div_ne_zero e.1.2 (denPos _ sy ha).ne'))
    (div_ne_zero e.2 (denPos _ sy hb).ne') eq.symm

theorem doPos (hr : Ranked G r) (p : Pth G t i) :
    0 < resp (Lin.full G).mdl t i := by
  let L := Lin.full G
  suffices ∀ m, ∀ j, r j < m → Pth G t j → 0 < resp L.mdl t j from
    this _ i (Nat.lt_succ_self _) p
  intro m
  induction m with
  | zero => intro _ h; omega
  | succ m ih =>
    intro j h q
    by_cases e : j = t
    · subst j; rw [L.atDo hr]; exact one_pos
    rw [L.recDo hr e]
    have prev (u) (hu : u ∈ G j) (g : Pth G t u) : 0 < L.w j u * resp L.mdl t u :=
      mul_pos (Lin.pos G _ _) (ih _ (by have := hr _ _ hu; omega) g)
    apply sum_pos'
    · intro u hu
      by_cases g : Pth G t u
      · exact (prev _ hu g).le
      rw [L.noDo hr g,mul_zero]
    cases q with
    | id => contradiction
    | snoc d f => exact ⟨_,f,prev _ f d⟩

theorem Pth.isolate (p : Pth (under G {a}) t y) (ne : y ≠ a) :
    Pth (iso G a) t y := by
  apply Pth.barOf _ ne
  rwa [show under (under G {a}) {a} = under G {a} by funext x; ext z; simp [under]]

-- If a directed path omits either mediator, isolating that mediator makes
-- the formula response zero while the intervention response stays positive.
theorem cuts (hr : Ranked G r) (inj : Function.Injective r) (ha : t ≠ a)
    (hb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (val : AllId G t a b y) :
    ¬ Pth (under G {a}) t y ∧ ¬ Pth (under G {b}) t y := by
  constructor
  · intro p
    have rr := hr.sub (subI G a)
    have e := val _ (subI G a) (Lin.full _)
    have h : co (allP (iso G a)) t a = 0 :=
      coZero rr inj (fun f => isolated ha.symm f.flip)
    change _ = co (allP (iso G a)) t a * _ * _ at e
    rw [h,zero_mul,zero_mul] at e
    exact (doPos rr (p.isolate hya)).ne' e
  · intro p
    have rr := hr.sub (subI G b)
    have e := val _ (subI G b) (Lin.full _)
    have h : sl (allP (iso G b)) t b y = 0 := by
      rw [sl,res,coZero rr inj (isolated hyb.symm),
        coZero rr inj (fun f => isolated hb.symm f.flip),zero_mul,sub_zero,zero_div]
    change _ = _ * sl (allP (iso G b)) t b y at e
    rw [h,mul_zero] at e
    exact (doPos rr (p.isolate hyb)).ne' e

-- Retain edges whose sources can be reached from the treatment.
open Classical in
def flow (G : Graph (Fin n)) (t : Fin n) : Graph (Fin n) :=
  fun i => (G i).filter (fun j => Pth G t j)

theorem flow_iff : i ∈ flow G t j ↔ i ∈ G j ∧ Pth G t i := by
  simp [flow]
theorem subFlow (G : Graph (Fin n)) (t : Fin n) : (flow G t).Sub G :=
  fun _ _ e => (flow_iff.mp e).1

theorem Pth.flowing (p : Pth G t i) : Pth (flow G t) t i := by
  induction p with
  | id => exact .id
  | snoc q e ih => exact ih.snoc (flow_iff.mpr ⟨e,q⟩)

theorem flowDo (hr : Ranked G r) (p : Pth G t i) :
    resp (Lin.full (flow G t)).mdl t i = co (allP (flow G t)) t i := by
  let L := Lin.full (flow G t)
  have rr := hr.sub (subFlow G t)
  suffices ∀ m, ∀ u, r u < m → Pth G t u →
      resp L.mdl t u = co L.mdl.joint t u from this _ i (Nat.lt_succ_self _) p
  intro m
  induction m with
  | zero => intro u h; omega
  | succ m ih =>
    intro u e q
    by_cases h : u = t
    · subst u; rw [diagonal _ rr,L.atDo rr]
    rw [L.recDo rr h,co_sym,L.recCo rr (q.lt hr (Ne.symm h))]
    apply sum_congr rfl
    intro j hj
    rw [ih j (by have := rr _ _ hj; omega) (flow_iff.mp hj).2,co_sym]

theorem flowProd (hr : Ranked G r) (p : Pth G t i) (h : ∀ _ : Pth (under G {b}) t i, i = b) :
    co (allP (flow G t)) t i = co (allP (flow G t)) t b * co (allP (flow G t)) b i := by
  let L := Lin.full (flow G t)
  have rr := hr.sub (subFlow G t)
  suffices ∀ m, ∀ u, r u < m → Pth G t u → (Pth (under G {b}) t u → u = b) →
      co L.mdl.joint t u = co L.mdl.joint t b * co L.mdl.joint b u from
    this _ i (Nat.lt_succ_self _) p h
  intro m
  induction m with
  | zero => intro u e; omega
  | succ m ih =>
    intro u e q k
    by_cases he : u = b
    · subst u; rw [diagonal _ rr,mul_one]
    have ne : t ≠ u := by rintro rfl; exact he (k .id)
    have qb := ((q.cut b).resolve_left (fun z => he (k z))).2
    rw [co_sym _ t u,co_sym _ b u,L.recCo rr (q.lt hr ne),
      L.recCo rr (qb.lt hr (Ne.symm he)),mul_sum]
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj1,hj2⟩ := flow_iff.mp hj
    have z : Pth (under G {b}) t j → j = b := by
      intro f
      by_contra h1
      exact he (k (f.snoc (mem_sdiff.mpr ⟨hj1,by simpa⟩)))
    rw [co_sym _ j t,ih j (by have := rr _ _ hj; omega) hj2 z,co_sym _ j b]
    ring

-- If B comes before A, correlations with T factor through B for both A
-- and Y in the restricted graph. Validity would force the squared
-- correlation of A and B to equal one, contradicting strict positivity.
theorem reverseImpossible (M : BM G) (h : Sym M.joint) (ha : t ≠ a) (hb : t ≠ b)
    (hba : b ≠ a)
    (e : co M.joint t y = co M.joint t a * sl M.joint t a b * sl M.joint t b y)
    (p : co M.joint t y ≠ 0)
    (ea : co M.joint t a = co M.joint t b * co M.joint b a)
    (ey : co M.joint t y = co M.joint t b * co M.joint b y) : False := by
  have z : sl M.joint t b y = co M.joint b y := by
    apply mul_right_cancel₀ (denPos M h hb).ne'
    rw [slEq M h hb,res,den,ey]
    ring
  have one : co M.joint b a * sl M.joint t a b = 1 := by
    apply mul_left_cancel₀ p
    rw [mul_one]
    conv_rhs => rw [e,ea,z]
    rw [ey]
    ring
  have eq := slEq M h ha b
  unfold res den at eq
  rw [co_sym _ a b,ea] at eq
  have bad : co M.joint b a ^ 2 = 1 := by
    calc
      _ = co M.joint b a * (sl M.joint t a b *
          (1 - (co M.joint t b * co M.joint b a)^2)) +
          (co M.joint t b * co M.joint b a)^2 := by rw [eq]; ring
      _ = 1 := by rw [← mul_assoc,one]; ring
  have d := denPos M h hba
  rw [den,bad] at d
  simp at d

theorem orderPath (hr : Ranked G r) (ha : t ≠ a) (hb : t ≠ b) (hab : a ≠ b)
    (val : AllId G t a b y) (p : Pth G t y)
    (ca : ¬ Pth (under G {a}) t y) (cb : ¬ Pth (under G {b}) t y) :
    r a < r b := by
  by_contra h
  obtain ⟨pa,qa⟩ := (p.cut a).resolve_left ca
  have f : ¬ Pth (under G {b}) t a := by
    intro q
    rcases qa.cut b with x|x
    · exact cb (q.cat x)
    exact h (x.1.lt hr hab)
  have rr := hr.sub (subFlow G t)
  let L := Lin.full (flow G t)
  have e := val _ (subFlow G t) L
  have eq := flowDo hr p
  have pos := doPos rr p.flowing
  rw [eq] at e pos
  exact reverseImpossible L.mdl ⟨L.symm,total _ rr⟩ ha hb hab.symm e pos.ne'
    (flowProd hr pa (fun x => (f x).elim)) (flowProd hr p (fun x => (cb x).elim))

theorem necessary : Formula.Necessary F C := by
  intro n G hG v hv valid
  obtain ⟨r,hr,inj⟩ := ordered hG
  have val : AllId G (v 0) (v 2) (v 3) (v 1) := by
    intro H s
    exact formulaId hv (hr.sub s) (fun c => Formula.Valid.anti s (valid c))
  have ha : v 0 ≠ v 2 := hv.ne (by decide)
  have hb : v 0 ≠ v 3 := hv.ne (by decide)
  have hy : v 0 ≠ v 1 := hv.ne (by decide)
  have hab : v 2 ≠ v 3 := hv.ne (by decide)
  obtain ⟨ca,cb⟩ := cuts hr inj ha hb (hv.ne (by decide)) (hv.ne (by decide)) val
  exact assembleGraph hv hr (forcePaths hr inj ha hb hy val)
    (fun p => ⟨ca,cb,orderPath hr ha hb hab val p ca cb⟩)

end

end IdTheory.Discovered.Shape51

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.C :=
  IdTheory.Discovered.Shape51.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape51.necessary

#print axioms IdTheory.Discovered.Shape51.necessary
