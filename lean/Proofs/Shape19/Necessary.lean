import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape19

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({A} ⊥ {Y} | {T} in G))) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar A,T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[2, 0], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [2] [3])))))
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

/-!
## Necessity for the nested sum

We test validity on positive binary models whose conditional means are
linear combinations of parent signs. In these models the nested sum yields
a product of two regression coefficients. Clearing their denominators
gives the identity `Eqn` for every choice of weights and every subgraph.

When T cannot reach Y, the two partial covariances have zero product.
Interpolation shows that one of them vanishes identically. We translate
this into separation using common ancestors. When T can reach Y, we apply
the same argument after cutting outgoing edges at T or A. Randomizing T
then gives an additional restriction on the possible connections to B.
-/

/-! ## Reachability, common ancestors and moral separation -/

noncomputable section
variable {I : Type} {G H : Graph I} {x y z t a b : I}

/-- Directed reachability, including a path of length zero. -/
def R (G : Graph I) := Relation.ReflTransGen (fun i j => i ∈ G j)
/-- Two vertices have a common ancestor, possibly one of the endpoints. -/
def J (G : Graph I) (x y : I) := ∃ u, R G u x ∧ R G u y

theorem rr : R G x x := .refl
theorem R.next (h : R G x y) (e : y ∈ G z) : R G x z := Relation.ReflTransGen.tail h e
theorem R.thenR (h : R G x y) (e : R G y z) : R G x z := Relation.ReflTransGen.trans h e
theorem R.sub (h : R G x y) (p : G.Sub H) : R H x y := by
  induction h with
  | refl => exact rr
  | tail _ e ih => exact ih.next (p _ e)
theorem R.rank {r : I → ℕ} (hr : ∀ i, ∀ j ∈ G i, r j < r i)
    (h : R G x y) : r x ≤ r y := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact le_trans ih (hr _ _ e).le
theorem R.lt {r : I → ℕ} (hr : ∀ i, ∀ j ∈ G i, r j < r i)
    (h : R G x y) (hne : x ≠ y) : r x < r y := by
  rcases Relation.ReflTransGen.cases_tail h with e | ⟨c,p,q⟩
  · exact (hne e.symm).elim
  · exact lt_of_le_of_lt (R.rank hr p) (hr _ _ q)
theorem R.anti (hG : Acyclic G) (h : R G x y) (k : R G y x) : x = y := by
  obtain ⟨r,hr⟩ := hG
  exact by_contra fun n => (R.lt hr h n).not_ge (R.rank hr k)
theorem R.join (h : R G x y) : J G x y := ⟨x,rr,h⟩
theorem J.swap (h : J G x y) : J G y x := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨i,q,p⟩
theorem J.sub (h : J G x y) (p : G.Sub H) : J H x y := by
  obtain ⟨i,f,g⟩ := h
  exact ⟨i,f.sub p,g.sub p⟩

variable [DecidableEq I]
def U (G : Graph I) (z : I) := under G {z}
/-- In the graph with outgoing edges of z cut, x and y have no common
ancestor, and at least one of them shares no ancestor with z. The latter
clause rules out connections opened by conditioning on z. -/
def S (G : Graph I) (x y z : I) :=
  ¬ J (U G z) x y ∧ (¬ J (U G z) x z ∨ ¬ J (U G z) y z)

theorem subU : (U G z).Sub G := fun _ _ h => (mem_sdiff.mp h).1
theorem subB {D : Finset I} : (bar G D).Sub G := by
  intro i j h
  unfold bar at h
  split at h <;> simp_all
theorem uedge : x ∈ U G z y ↔ x ∈ G y ∧ x ≠ z := by simp [U,under]
theorem R.up (p : R (U G z) x y) : R G x y := p.sub subU
theorem R.start (p : R (U G z) x y) (n : y ≠ z) : x ≠ z := by
  rintro rfl
  rcases Relation.ReflTransGen.cases_head p with e | ⟨_,h,_⟩
  · exact n (by grind)
  · exact (uedge.mp h).2 rfl
theorem R.splitU (p : R G x y) (z : I) :
    R (U G z) x y ∨ (R (U G z) x z ∧ R G z y) := by
  induction p with
  | refl => exact .inl rr
  | @tail i j _ e ih =>
    rcases ih with p | ⟨p,q⟩
    · by_cases n : i = z
      · subst i
        exact .inr ⟨p,rr.next e⟩
      · exact .inl (p.next (uedge.mpr ⟨e,n⟩))
    · exact .inr ⟨p,q.next e⟩
theorem R.finU (p : R G x z) : R (U G z) x z :=
  (p.splitU z).elim id And.left
theorem R.avoid (p : R G x y) (n : ¬R G z y) : R (U G z) x y :=
  (p.splitU z).resolve_right fun h => n h.2
theorem R.barpath {D : Finset I} (p : R G x y)
    (n : ∀ i ∈ D, R G x i → R G i y → i = x) : R (bar G D) x y := by
  induction p with
  | refl => exact rr
  | @tail i j p e ih =>
    by_cases h : j ∈ D
    · rw [n j h (R.next p e) rr]
      exact rr
    · exact (ih fun k hk f g => n k hk f (g.next e)).next (by simpa [bar,h])
theorem R.root {D : Finset I} (p : R (bar G D) x y) (hy : y ∈ D) : x = y := by
  rcases Relation.ReflTransGen.cases_tail p with e | ⟨i,_,h⟩
  · exact e.symm
  · simp [bar,hy] at h
theorem R.cutIn (p : R G x y) : R (bar G {x}) x y :=
  p.barpath (by simp)
theorem R.inUbar (p : R (U G z) x y) (n : y ≠ z) :
    R (U (bar G {z}) z) x y := by
  induction p with
  | refl => exact rr
  | @tail i j _ e ih =>
    obtain ⟨e',ni⟩ := uedge.mp e
    exact (ih ni).next (uedge.mpr ⟨by simpa [bar,n],ni⟩)

variable [Fintype I]

theorem ancR {D : Finset I} (p : x ∈ ancestors G D) : ∃ y ∈ D, R G x y := by
  unfold ancestors at p
  generalize Fintype.card I = k at p
  induction k generalizing x with
  | zero => exact ⟨x,p,rr⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at p
    simp only [addParents,mem_union,mem_filter,mem_univ,true_and] at p
    rcases p with p | ⟨i,hi,e⟩
    · exact ih p
    obtain ⟨y,f,g⟩ := ih hi
    exact ⟨y,f,(rr.next e).thenR g⟩

/-- The ancestors of x in the cut graph form a closed set under
moral adjacency outside D. This separates x from y in both directions. -/
theorem sepDir {D : Finset I} (nx : x ∉ D) (ny : y ∉ D)
    (h : ¬ J (under G D) x y)
    (hx : ∀ z ∈ D, ¬ J (under G D) x z) :
    DSepDir G {x} {y} D ∧ DSepDir G {y} {x} D := by
  let A := ancestors G ({x} ∪ {y} ∪ D)
  let L := fun i => R (under G D) i x
  have step : ∀ i j, i ∉ D → j ∉ D → moralAdj G A i j → L i → L j := by
    have f : ∀ i c, i ∉ D → c ∈ A → i ∈ G c → L i → L c := by
      intro i c ni hc e li
      obtain ⟨d,hd,p⟩ := ancR hc
      have path : ∃ v, (v = x ∨ v = y ∨ v ∈ D) ∧ R (under G D) c v := by
        simp at hd
        clear e li hc
        induction p using Relation.ReflTransGen.head_induction_on with
        | refl => exact ⟨_,by tauto,rr⟩
        | @head a b e _ ih =>
          by_cases ha : a ∈ D
          · exact ⟨a,.inr (.inr ha),rr⟩
          obtain ⟨v,hv,pv⟩ := ih
          exact ⟨v,hv,(rr.next (mem_sdiff.mpr ⟨e,ha⟩)).thenR pv⟩
      obtain ⟨v,hv,pv⟩ := path
      have hj : J (under G D) x v := ⟨i,li,(rr.next (mem_sdiff.mpr ⟨e,ni⟩)).thenR pv⟩
      rcases hv with rfl | rfl | hv
      · exact pv
      · exact (h hj).elim
      · exact (hx _ hv hj).elim
    rintro i j ni nj ⟨_,hj,e|e|⟨c,hc,e,g⟩⟩ li
    · exact (rr.next (mem_sdiff.mpr ⟨e,nj⟩)).thenR li
    · exact f i j ni hj e li
    · exact (rr.next (mem_sdiff.mpr ⟨g,nj⟩)).thenR (f i c ni hc e li)
  have reach : ∀ (P : I → Prop) (s : I),
      (∀ i j, i ∉ D → j ∉ D → moralAdj G A i j → P i → P j) →
      P s → ∀ k i, i ∈ (addNeighbours G A D)^[k] ({s} \ D) → i ∉ D ∧ P i := by
    intro P s m hs k
    induction k with
    | zero =>
      intro i hi
      change i ∈ ({s} : Finset I) \ D at hi
      simp at hi
      exact ⟨hi.2,hi.1.symm ▸ hs⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and] at hi
      rcases hi with hi | ⟨ni,j,hj,e⟩
      · exact ih i hi
      exact ⟨ni,m j i (ih j hj).1 ni e (ih j hj).2⟩
  have nly : ¬L y := fun p => h ⟨y,p,rr⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hy
    have eq := mem_singleton.mp (mem_sdiff.mp hy).1
    subst i
    exact nly (reach L x step rr _ y hi).2
  · unfold DSepDir
    rw [union_comm ({y} : Finset I)]
    apply disjoint_left.mpr
    intro i hi hx'
    have eq := mem_singleton.mp (mem_sdiff.mp hx').1
    subst i
    refine (reach (fun v => ¬ L v) y ?_ nly _ x hi).2 rr
    rintro i j ni nj ⟨u,v,e|e|⟨c,hc,f,g⟩⟩ l k
    · exact l (step j i nj ni ⟨v,u,.inr (.inl e)⟩ k)
    · exact l (step j i nj ni ⟨v,u,.inl e⟩ k)
    · exact l (step j i nj ni ⟨v,u,.inr (.inr ⟨c,hc,g,f⟩)⟩ k)

theorem sep0 (p : ¬J G x y) : DSep G {x} {y} ∅ :=
  sepDir (by simp) (by simp) (by simpa) (by simp)

theorem S.ds (p : S G x y z) (nx : x ≠ z) (ny : y ≠ z) : DSep G {x} {y} {z} := by
  rcases p with ⟨h,hx|hy⟩
  · exact sepDir (by simp [nx]) (by simp [ny]) h (by simpa [U] using hx)
  · exact DSep.symm (sepDir (by simp [ny]) (by simp [nx]) (fun j => h (J.swap j))
      (by simpa [U] using hy))

end

/-! ## Binary models with linear conditional means -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G H : Graph I} {i j k t : I}

abbrev Bit := Fin 2
def s (v : Bit) : ℝ := if v = 0 then 1 else -1
@[simp] theorem s0 : s 0 = 1 := by rfl
@[simp] theorem s1 : s 1 = -1 := by rfl
theorem casesBit (v : Bit) : v = 0 ∨ v = 1 := by revert v; decide
theorem ss (v : Bit) : s v * s v = 1 := by rcases casesBit v with rfl|rfl <;> simp

/-- Nonnegative weights with each row summing to less than one.
This strict bound makes both entries of every conditional table positive. -/
structure W (G : Graph I) where
  w : I → I → ℝ
  nn : ∀ i j, 0 ≤ w i j
  small : ∀ i, ∑ j ∈ G i, w i j < 1

namespace W
variable (w : W G)

def full (G : Graph I) : W G where
  w i _ := 1 / ((G i).card + 1 : ℝ)
  nn i _ := by have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _; exact div_nonneg (by norm_num) (by linarith)
  small i := by
    have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one, div_lt_one (by linarith)]
    linarith
omit [Fintype I] [DecidableEq I] in
theorem fullPos (i j : I) : 0 < (full G).w i j := by
  have : (0:ℝ) ≤ (G i).card := Nat.cast_nonneg _
  exact div_pos (by norm_num) (by linarith)

def mu (i : I) (x : I → Bit) := ∑ j ∈ G i, w.w i j * s (x j)
omit [Fintype I] [DecidableEq I] in
theorem mu_local (i : I) {x x' : I → Bit} (h : ∀ j ∈ G i, x j = x' j) :
    w.mu i x = w.mu i x' :=
  sum_congr rfl fun j hj => by rw [h j hj]

def m : Model G (fun _ => Bit) where
  cpt i x v := (1 + s v * w.mu i x) / 2
  local_ i x x' h := by rw [w.mu_local i h]
  pos i x v := by
    have h : |w.mu i x| < 1 := by
      refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
      convert w.small i using 1
      apply sum_congr rfl
      intro j _
      rcases casesBit (x j) with e|e <;> simp [e, abs_of_nonneg (w.nn i j)]
    have q := abs_lt.mp h
    rcases casesBit v with rfl|rfl <;> simp only [s0,s1] <;> linarith
  norm i x := by rw [Fin.sum_univ_two,s0,s1]; ring

def c (i j : I) := ∑ x, w.m.joint x * (s (x i) * s (x j))
/-- Expected sign at i when t is set to bit zero (sign +1). -/
def d (t i : I) := ∑ x, w.m.doJoint {t} (fun _ => 0) x * s (x i)
def part (i j k : I) := w.c i j - w.c i k * w.c j k
def den (i j : I) := 1 - w.c i j ^ 2

theorem sym (i j : I) : w.c i j = w.c j i := by unfold c; apply sum_congr rfl; intros; ring
theorem psym (i j k : I) : w.part i j k = w.part j i k := by
  unfold part
  rw [w.sym i j,mul_comm]

theorem mass (hg : Acyclic G) : ∑ x, w.m.joint x = 1 := by
  rw [← w.m.doJoint_empty (fun _ => 0)]
  exact w.m.sum_doJoint hg _ _
theorem diag (hg : Acyclic G) (i : I) : w.c i i = 1 := by simp only [c,ss,mul_one,w.mass hg]
theorem dself (hg : Acyclic G) (t : I) : w.d t t = 1 := by
  unfold d
  rw [← w.m.sum_doJoint hg {t} (fun _ => 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x t = 0 <;> simp [Model.doJoint,h]

def flip (x : I → Bit) : I → Bit := fun i => if x i = 0 then 1 else 0
omit [Fintype I] [DecidableEq I] in
theorem flip_s (x : I → Bit) (i : I) : s (flip x i) = - s (x i) := by
  rcases casesBit (x i) with h|h <;> simp [flip,h]
omit [DecidableEq I] in
theorem invariant (x : I → Bit) : w.m.joint (flip x) = w.m.joint x := by
  refine prod_congr rfl fun i _ => ?_
  have h : w.mu i (flip x) = - w.mu i x := by simp [mu,flip_s, sum_neg_distrib]
  simp only [m,h,flip_s,neg_mul_neg]

theorem avg (f : (I → Bit) → ℝ) :
    ∑ x, w.m.joint x * f x = ∑ x, w.m.joint x * ((f x + f (flip x))/2) := by
  have h : Function.Involutive (flip (I:=I)) := by
    intro x
    funext i
    rcases casesBit (x i) with e|e <;> simp [flip,e]
  have e : ∑ x, w.m.joint x * f (flip x) = ∑ x, w.m.joint x * f x :=
    Fintype.sum_equiv (h.toPerm flip) _ _ fun x => by
      change _ = w.m.joint (flip x) * f (flip x)
      rw [w.invariant]
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,e]
  ring

theorem one (hg : Acyclic G) (i : I) (z : I → Bit) :
    marg w.m.joint {i} z = 1/2 := by
  have e : marg w.m.joint {i} z = ∑ x, w.m.joint x * ((1+s (x i)*s (z i))/2) := by
    rw [marg,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [mem_singleton,forall_eq]
    rcases casesBit (x i) with f|f <;> rcases casesBit (z i) with g|g <;> norm_num [f,g]
  rw [e,w.avg]
  simp only [flip_s,neg_mul, show ∀ a : ℝ, ((1+a)/2+(1+ -a)/2)/2 = 1/2 from by intro; ring,
    ← sum_mul,w.mass hg,one_mul]

theorem two (hg : Acyclic G) (i j : I) (z : I → Bit) :
    marg w.m.joint {i,j} z = (1 + s (z i)*s (z j)*w.c i j)/4 := by
  have ind : ∀ a b : Bit, (if a = b then (1:ℝ) else 0) = (1+s a*s b)/2 := by
    intro a b
    rcases casesBit a with rfl|rfl <;> rcases casesBit b with rfl|rfl <;> norm_num
  let f := fun x : I → Bit => ((1+s (x i)*s (z i))/2)*((1+s (x j)*s (z j))/2)
  have e : marg w.m.joint {i,j} z = ∑ x, w.m.joint x * f x := by
    rw [marg,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [f,← ind,Finset.mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    split_ifs <;> simp_all
  rw [e,w.avg]
  have g : ∀ x, (f x + f (flip x))/2 = (1 + s (z i)*s (z j)*(s (x i)*s (x j)))/4 := by
    intro x
    simp only [f,flip_s]
    ring
  simp only [g, ← mul_div_assoc, mul_add, mul_one]
  -- collect the second moment
  rw [← sum_div,sum_add_distrib,w.mass hg]
  unfold c
  simp only [mul_sum]
  congr 2
  apply sum_congr rfl
  intros
  ring

theorem three (hg : Acyclic G) (i j k : I) (z : I → Bit) :
    marg w.m.joint {i,j,k} z =
      (1 + s (z i)*s (z j)*w.c i j + s (z i)*s (z k)*w.c i k +
        s (z j)*s (z k)*w.c j k)/8 := by
  let l := fun i (x : I → Bit) => (1+s (x i)*s (z i))/2
  have ind : ∀ i x, l i x = if x i = z i then (1:ℝ) else 0 := by
    intro i x
    unfold l
    rcases casesBit (x i) with e|e <;> rcases casesBit (z i) with g|g <;> norm_num [e,g]
  let f := fun x : I → Bit => l i x * l j x * l k x
  have e : marg w.m.joint {i,j,k} z = ∑ x, w.m.joint x * f x := by
    rw [marg,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [f,ind,Finset.mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    by_cases a : x i = z i <;> by_cases b : x j = z j <;> simp [a,b]
  rw [e,w.avg]
  have g : ∀ x, w.m.joint x * ((f x + f (flip x))/2) =
      (w.m.joint x + s (z i)*s (z j)*(w.m.joint x * (s (x i)*s (x j))) +
       s (z i)*s (z k)*(w.m.joint x * (s (x i)*s (x k))) +
       s (z j)*s (z k)*(w.m.joint x * (s (x j)*s (x k))))/8 := by
    intro x
    simp only [f,l,flip_s]
    ring
  simp only [g,← sum_div,sum_add_distrib,w.mass hg,c,mul_sum]

theorem posM (D : Finset I) (x : I → Bit) : 0 < marg w.m.joint D x :=
  marg_pos (fun _ => (prod_pos fun i _ => w.m.pos i _ _).le) _ (prod_pos fun i _ => w.m.pos i _ _)

theorem nonzero (hg : Acyclic G) (h : i ≠ j) : w.den i j ≠ 0 := by
  have p := w.posM {i,j} (fun _ => 0)
  have q := w.posM {i,j} (Function.update (fun _ => 0) i 1)
  rw [w.two hg] at p q
  simp [h.symm] at p q
  have l : 0 < 1 + w.c i j := by linarith
  have u : 0 < 1 - w.c i j := by linarith
  unfold den
  exact ne_of_gt (by nlinarith [mul_pos l u])

def beta (i j k : I) := w.part i j k / w.den j k

theorem con2 (hg : Acyclic G) (i j : I) (z : I → Bit) :
    cond w.m.joint {i} {j} z = (1 + s (z i)*s (z j)*w.c i j)/2 := by
  rw [cond,← insert_eq,w.one hg,w.two hg]
  ring

theorem con3 (hg : Acyclic G) (i : I) (h : j ≠ k) (z : I → Bit) :
    cond w.m.joint {i} {j,k} z =
      (1 + s (z i)*(w.beta i j k * s (z j) + w.beta i k j * s (z k)))/2 := by
  have p := w.posM {j,k} z
  have n := w.nonzero hg h
  rw [cond,← insert_eq,div_eq_iff p.ne',w.two hg,w.three hg]
  unfold beta part den
  rw [w.sym k j]
  apply mul_left_cancel₀ n
  unfold den
  unfold den at n
  generalize w.c j k = a at n ⊢
  generalize w.c i j = b
  generalize w.c i k = c'
  generalize s (z i) = v
  have alg : ∀ (x y : ℝ), (1-a^2)*((1+v*x*b+v*y*c'+x*y*a)/8)
      = ((1-a^2 + v*(((1-a^2)*((b-c'*a)/(1-a^2))) * x +
         ((1-a^2)*((c'-b*a)/(1-a^2)))*y))/2)*((1+x*y*a)/4) →
      (1-a^2)*((1+v*x*b+v*y*c'+x*y*a)/8)
      = (1-a^2)*(((1+v*((b-c'*a)/(1-a^2)*x+(c'-b*a)/(1-a^2)*y))/2)*((1+x*y*a)/4)) := by
    intro x y he
    rw [he]
    ring
  apply alg
  have na : 1-a^2 ≠ 0 := by assumption
  rw [mul_div_cancel₀ _ na, mul_div_cancel₀ _ na]
  rcases casesBit (z j) with f|f <;> rcases casesBit (z k) with g|g <;>
    simp only [f,g,s0,s1] <;> ring

end W
end

/-! ## Evaluation of the nested formula -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {t y a b : I}
/-- The predicted sign is the coefficient of T in the regression of A
on T and B times the coefficient of A in the regression of Y on A and T.
Here we equate it to the interventional mean and clear both denominators. -/
def Eqn (G : Graph I) (t y a b : I) :=
  ∀ w : W G, w.part t a b * w.part a y t = w.d t y * w.den t b * w.den a t

namespace W
variable (w : W G)

theorem avgSign (hg : Acyclic G) (t y : I) :
    w.d t y = 2 * w.m.effect t y (fun _ => 0) - 1 := by
  unfold d Model.effect marg
  rw [sum_filter,← w.m.sum_doJoint hg {t} (fun _ => 0),mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  simp only [mem_singleton,forall_eq]
  rcases casesBit (x y) with h|h <;> simp [h]
  ring

theorem inner (hg : Acyclic G) (y b : I) (ha : a ≠ t) (hy : y ≠ t) (h : b ≠ t) (z : I → Bit) :
    (Formula.sum {t} (.mul (.prob t {b}) (.prob y {t,a}))).eval w.m.joint z =
      (1 + s (z y) * w.beta y a t * s (z a) + s (z y) * w.beta y t a * w.c t b * s (z b))/2 := by
  rw [Formula.eval_sum]
  change ∑ x ∈ off {t} z, _ = _
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  simp only [Formula.eval_mul, Formula.eval_prob, Fin.sum_univ_two,w.con2 hg,w.con3 hg _ ha.symm,
    Function.update_self, Function.update_of_ne ha, Function.update_of_ne h,Function.update_of_ne hy,s0,s1]
  ring

theorem calcF (hg : Acyclic G) (r : Fin 4 → I) (hr : Function.Injective r) :
    (F.map r).eval w.m.joint (fun _ => 0) =
      (1+w.beta (r 2) (r 0) (r 3) * w.beta (r 1) (r 2) (r 0))/2 := by
  have ta : r 0 ≠ r 2 := hr.ne (by decide)
  have tb : r 0 ≠ r 3 := hr.ne (by decide)
  have ab : r 2 ≠ r 3 := hr.ne (by decide)
  have B : ∀ x, cond w.m.joint {r 3} ∅ x = 1/2 := by
    intro x
    rw [cond,union_empty,w.one hg,marg_empty,w.mass hg,div_one]
  have h := w.inner hg (r 1) (r 3) ta.symm (hr.ne (by decide)) tb.symm
  have ya : r 1 ≠ r 2 := hr.ne (by decide)
  have yb : r 1 ≠ r 3 := hr.ne (by decide)
  simp only [F,Formula.map,image_insert,image_empty,image_singleton]
  rw [Formula.eval_sum]
  change ∑ x ∈ off {r 2,r 3} (fun _ => 0), _ = _
  rw [sum_off_insert (by simpa using ab : r 2 ∉ ({r 3} : Finset I)), ← insert_empty_eq (r 3),
    sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  simp only [insert_empty_eq,Fin.sum_univ_two,Formula.eval_mul,h,Formula.eval_prob,B,w.con3 hg _ tb,
    Function.update_self,Function.update_of_ne ta,Function.update_of_ne ab.symm,
    Function.update_of_ne tb,Function.update_of_ne ya,Function.update_of_ne yb,s0,s1]
  ring

end W

theorem validity {n : ℕ} {G : Graph (Fin n)} (hg : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    Eqn G (r 0) (r 1) (r 2) (r 3) := by
  intro w
  have h := w.avgSign hg (r 0) (r 1)
  rw [← hv (fun _ => 2) w.m _,w.calcF hg r hr] at h
  have q : w.d (r 0) (r 1) = w.beta (r 2) (r 0) (r 3) * w.beta (r 1) (r 2) (r 0) := by linarith
  unfold W.beta at q
  rw [w.psym (r 2) (r 0),w.psym (r 1) (r 2),div_mul_div_comm] at q
  rw [mul_assoc]
  exact (eq_div_iff (mul_ne_zero (w.nonzero hg (hr.ne (by decide : (0:Fin 4) ≠ 3)))
    (w.nonzero hg (hr.ne (by decide : (2:Fin 4) ≠ 0))))).mp q |>.symm

end

/-! ## Moment recurrences and their graphical support -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G H : Graph I} {i j k t : I}
variable {r : I → ℕ}

/-- Sum out the highest ranked variable first. If several variables
tie, prefer i so that all earlier eliminations leave f unchanged. -/
theorem elimLast (hr : ∀ i, ∀ j ∈ G i, r j < r i) (M : Model G (fun _ => Bit))
    (f : (I → Bit) → ℝ) (fixed : ∀ j, r i < r j → ∀ x u, f (Function.update x j u) = f x)
    (zero : ∀ x, ∑ u, M.cpt i x u * f (Function.update x i u) = 0)
    (A : Finset I) (hi : i ∈ A) (z : I → Bit) :
    ∑ x ∈ off A z, (∏ j ∈ A, M.cpt j x (x j)) * f x = 0 := by
  induction A using Finset.strongInduction with
  | H A ih =>
    obtain ⟨m,hm,hmax⟩ := A.exists_max_image
      (fun j => 2 * r j + if j = i then 1 else 0) ⟨_,hi⟩
    have le : ∀ j ∈ A, r j ≤ r m := by
      intro j hj
      specialize hmax j hj
      split at hmax <;> split at hmax <;> omega
    have hrest := notMem_erase m A
    rw [← insert_erase hm,sum_off_insert hrest]
    have eq : ∀ x : I → Bit, ∀ u : Bit,
        (∏ j ∈ insert m (A.erase m), M.cpt j (Function.update x m u)
            (Function.update x m u j)) =
          (∏ j ∈ A.erase m, M.cpt j x (x j)) * M.cpt m x u := by
      intro x u
      have e : ∀ j ∈ A, M.cpt j (Function.update x m u) = M.cpt j x := by
        intro j hj
        apply M.local_
        intro k hk
        exact Function.update_of_ne (show k ≠ m from fun he =>
          (ne_of_lt (lt_of_lt_of_le (hr j k hk) (le j hj))) (congrArg r he)) _ _
      rw [prod_insert hrest,Function.update_self,e m hm,mul_comm]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [e j (mem_of_mem_erase hj),Function.update_of_ne (ne_of_mem_erase hj)]
    simp only [eq,mul_assoc,← mul_sum]
    by_cases h : m = i
    · subst m
      simp [zero]
    · have hlt : r i < r m := by
        have q := hmax i hi
        simp [h] at q
        omega
      simp only [fixed m hlt,← sum_mul,M.norm,one_mul]
      exact ih _ (erase_ssubset hm) (mem_erase.mpr ⟨Ne.symm h,hi⟩)

namespace W
variable (w : W G)

theorem recur (hr : ∀ i, ∀ j ∈ G i, r j < r i)
    (D : Finset I) (hi : i ∉ D) (g : (I → Bit) → ℝ)
    (fixg : ∀ j, r i ≤ r j → ∀ x u, g (Function.update x j u) = g x) :
    ∑ x, w.m.doJoint D (fun _ => 0) x * (g x * s (x i)) =
      ∑ j ∈ G i, w.w i j * (∑ x, w.m.doJoint D (fun _ => 0) x * (g x * s (x j))) := by
  let f := fun x : I → Bit => g x * (s (x i) - w.mu i x)
  have e : ∀ j, r i ≤ r j → ∀ x u, w.mu i (Function.update x j u) = w.mu i x := by
    intro j hj x u
    apply w.mu_local
    intro k hk
    exact Function.update_of_ne (show k ≠ j from fun he =>
      (ne_of_lt (lt_of_lt_of_le (hr i k hk) hj)) (congrArg r he)) _ _
  have fixed : ∀ j, r i < r j → ∀ x u, f (Function.update x j u) = f x := by
    intro j hj x u
    have ne : i ≠ j := fun eq => hj.ne (congrArg r eq)
    simp only [f,e j hj.le,fixg j hj.le,Function.update_of_ne ne]
  have zero : ∀ x, ∑ u, w.m.cpt i x u * f (Function.update x i u) = 0 := by
    intro x
    simp only [f,Fin.sum_univ_two,fixg i le_rfl,e i le_rfl,Function.update_self,m,s0,s1]
    ring
  have z : ∑ x, w.m.doJoint D (fun _ => 0) x * f x = 0 := by
    rw [← elimLast hr w.m f fixed zero (univ \ D) (by simp [hi]) (fun _ => 0)]
    unfold off Model.doJoint
    rw [sum_filter]
    simp only [mem_sdiff,mem_univ,true_and,not_not,ite_mul,zero_mul]
  simp only [f,mul_sub,sum_sub_distrib,sub_eq_zero] at z
  rw [z]
  simp only [mu,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intros
  ring

theorem cstep (hr : ∀ i, ∀ j ∈ G i, r j < r i) (h : r j ≤ r i) (n : j ≠ i) :
    w.c j i = ∑ k ∈ G i, w.w i k * w.c j k := by
  -- break tied ranks in favor of the second endpoint
  let r' := fun a => 2 * r a + if a = i then 1 else 0
  have q : ∀ a, ∀ b ∈ G a, r' b < r' a := by
    intro a b e
    have := hr a b e
    unfold r'
    split <;> split <;> omega
  have l : r' j < r' i := by simp [r',n]; omega
  have eq := w.recur q ∅ (notMem_empty i) (fun x => s (x j)) (by
    intro k hk x u
    exact congrArg s (Function.update_of_ne
      (show j ≠ k from fun he => (lt_of_lt_of_le l hk).ne (congrArg r' he)) _ _))
  simpa only [Model.doJoint_empty,c] using eq

theorem dstep (hg : Acyclic G) (n : i ≠ t) :
    w.d t i = ∑ j ∈ G i, w.w i j * w.d t j := by
  obtain ⟨r,hr⟩ := hg
  simpa only [one_mul,d] using w.recur hr {t} (by simpa using n : i ∉ ({t} : Finset I))
    (fun _ => 1) (by intros; rfl)

theorem dSupport (hg : Acyclic G) (t i : I) :
    0 ≤ w.d t i ∧ (¬ R G t i → w.d t i = 0) ∧
      ((∀ i j, 0 < w.w i j) → R G t i → 0 < w.d t i) := by
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases e : i = t
    · subst i
      simp [w.dself hg,rr]
    rw [w.dstep hg e]
    have nn : ∀ j ∈ G i, 0 ≤ w.w i j * w.d t j := fun j hj =>
      mul_nonneg (w.nn i j) (ih j (hr i j hj)).1
    refine ⟨sum_nonneg nn,?_,?_⟩
    · intro n
      refine sum_eq_zero fun j hj => ?_
      rw [(ih j (hr i j hj)).2.1 (fun p => n (p.next hj)),mul_zero]
    · intro hw p
      rcases Relation.ReflTransGen.cases_tail p with f | ⟨j,hj,g⟩
      · exact (e f).elim
      exact sum_pos' nn ⟨j,g,mul_pos (hw i j) ((ih j (hr i j g)).2.2 hw hj)⟩

def Good (i j : I) :=
    0 ≤ w.c i j ∧ (¬ J G i j → w.c i j = 0) ∧
      ((∀ i j, 0 < w.w i j) → J G i j → 0 < w.c i j)

theorem Good.symm {w : W G} (h : w.Good i j) : w.Good j i := by
  unfold Good
  rw [w.sym j i]
  exact ⟨h.1,fun n => h.2.1 (fun p => n p.swap),fun g p => h.2.2 g p.swap⟩

theorem goodStep (hr : ∀ i, ∀ j ∈ G i, r j < r i) (h : r j ≤ r i) (n : j ≠ i)
    (ih : ∀ k ∈ G i, w.Good j k) : w.Good j i := by
  unfold Good
  rw [w.cstep hr h n]
  have nn : ∀ k ∈ G i, 0 ≤ w.w i k * w.c j k := fun k hk =>
      mul_nonneg (w.nn i k) (ih k hk).1
  refine ⟨sum_nonneg nn,?_,?_⟩
  · intro no
    refine sum_eq_zero fun k hk => ?_
    rw [(ih k hk).2.1 (by rintro ⟨v,p,q⟩; exact no ⟨v,p,q.next hk⟩),mul_zero]
  · rintro hw ⟨v,p,q⟩
    rcases Relation.ReflTransGen.cases_tail q with f | ⟨k,hk,g⟩
    · subst v
      exact ((R.lt hr p (Ne.symm n)).not_ge h).elim
    exact sum_pos' nn ⟨k,g,mul_pos (hw i k) ((ih k g).2.2 hw ⟨v,p,hk⟩)⟩

theorem good (hg : Acyclic G) (i j : I) : w.Good i j := by
  obtain ⟨r,hr⟩ := hg
  have hp : ∀ n, ∀ a b, r a + r b ≤ n → w.Good a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b h
      by_cases he : a = b
      · subst b
        unfold Good
        rw [w.diag ⟨r,hr⟩]
        exact ⟨zero_le_one,fun no => (no (R.join rr)).elim,fun _ _ => zero_lt_one⟩
      rcases le_total (r a) (r b) with le|le
      · exact w.goodStep hr le he fun k hk => ih (r a + r k) (by have := hr b k hk; omega) _ _ le_rfl
      · exact (w.goodStep hr le (Ne.symm he) fun k hk =>
          ih (r b + r k) (by have := hr a k hk; omega) _ _ le_rfl).symm
  exact hp _ i j le_rfl

theorem rootC (hg : Acyclic G) (root : G t = ∅) (i : I) : w.d t i = w.c t i := by
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases e : i = t
    · subst i
      rw [w.dself hg,w.diag hg]
    by_cases p : R G t i
    · rw [w.dstep hg e,w.cstep hr (p.rank hr) (Ne.symm e)]
      exact sum_congr rfl fun j hj => by rw [ih j (hr i j hj)]
    · rw [(w.dSupport hg t i).2.1 p,(w.good hg t i).2.1]
      rintro ⟨x,f,g⟩
      rcases Relation.ReflTransGen.cases_tail f with f|⟨_,_,h⟩
      · exact p (f.symm ▸ g)
      · simp [root] at h

/-- If T is a root, all paths from T to Y pass through z, and z and Y
share no ancestor after cutting outgoing edges at z, the correlation factors. -/
theorem through (hg : Acyclic G) (root : G t = ∅)
    (z y : I) (path : ¬ R (U G z) t y) (no : ¬ J (U G z) z y) :
    w.c t y = w.c t z * w.c z y := by
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    by_cases eq : y = z
    · subst y
      rw [w.diag hg,mul_one]
    by_cases p : R G z y
    · have n : y ≠ t := fun e => path (by rw [e]; exact rr)
      rw [← w.rootC hg root y,w.dstep hg n,w.cstep hr (p.rank hr) (Ne.symm eq),mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [w.rootC hg root j]
      by_cases jz : j = z
      · subst j
        rw [w.diag hg]
        ring
      have g : j ∈ U G z y := uedge.mpr ⟨hj,jz⟩
      rw [ih j (hr y j hj) (fun q => path (q.next g))
        (by rintro ⟨v,f,q⟩; exact no ⟨v,f,q.next g⟩)]
      ring
    · have h : ¬ R G t y := fun q => path (q.avoid p)
      have f : ¬ J G z y := by
        rintro ⟨v,l,q⟩
        exact no ⟨v,l.finU,q.avoid p⟩
      rw [← w.rootC hg root y,(w.dSupport hg t y).2.1 h,(w.good hg z y).2.1 f,mul_zero]

end W
end

/-! ## Interpolation along segments of models -/

noncomputable section

abbrev Seg := {u : ℝ // 0 ≤ u ∧ u ≤ 1}
theorem many : (Set.univ : Set Seg).Infinite := by
  let f : ℕ → Seg := fun n => ⟨1 / ((n:ℝ)+1),by
    have q : (0:ℝ) ≤ n := Nat.cast_nonneg _
    exact ⟨div_nonneg zero_le_one (by linarith), (div_le_one (by linarith : (0:ℝ) < n+1)).mpr (by linarith)⟩⟩
  have e : Function.Injective f := by
    intro n m h
    have q := congrArg Subtype.val h
    simp [f] at q
    exact q
  exact (Set.infinite_range_of_injective e).mono (Set.subset_univ _)

-- A polynomial has a polynomial divided difference about every point.
inductive Poly : (Seg → ℝ) → Prop
  | const (c : ℝ) : Poly (fun _ => c)
  | step (f : Seg → ℝ) (g : Seg → Seg → ℝ) (p : ∀ a, Poly (g a))
      (e : ∀ a x, f x - f a = (x.val - a.val) * g a x) : Poly f

namespace Poly
variable {f g : Seg → ℝ}
theorem diff (p : Poly f) : ∃ h : Seg → Seg → ℝ, (∀ a, Poly (h a)) ∧
    ∀ a x, f x - f a = (x.val - a.val) * h a x := by
  cases p with
  | const c => exact ⟨fun _ _ => 0,fun _ => .const _,by intros; ring⟩
  | step _ g h e => exact ⟨g,h,e⟩
theorem idp : Poly (fun x => x.val) :=
  .step _ (fun _ _ => 1) (fun _ => .const _) (by intros; ring)
theorem addC (c : ℝ) (p : Poly f) : Poly (fun x => c + f x) := by
  obtain ⟨g,h,e⟩ := p.diff
  exact .step _ g h (by intro a x; rw [← e]; ring)
theorem plus (p : Poly f) (q : Poly g) : Poly (fun x => f x + g x) := by
  induction p generalizing g with
  | const c => exact addC _ q
  | step f h _ e ih =>
    obtain ⟨k,r,d⟩ := q.diff
    exact .step _ (fun a x => h a x + k a x) (fun a => ih a (r a))
      (by intro a x; rw [mul_add,← e,← d]; ring)
theorem mulC (c : ℝ) (p : Poly f) : Poly (fun x => c * f x) := by
  induction p with
  | const => exact .const _
  | step f h _ e ih =>
    exact .step _ (fun a x => c * h a x) ih
      (by intro a x; rw [← mul_sub,e]; ring)
theorem times (p : Poly f) (q : Poly g) : Poly (fun x => f x * g x) := by
  induction p with
  | const => exact mulC _ q
  | step f h _ e ih =>
    obtain ⟨k,r,d⟩ := q.diff
    refine .step _ (fun a x => h a x * g x + f a * k a x)
      (fun a => (ih a).plus (mulC _ (r a))) ?_
    intro a x
    calc
      _ = (f x - f a) * g x + f a * (g x - g a) := by ring
      _ = _ := by rw [e,d]; ring
theorem minus (p : Poly f) (q : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using p.plus (mulC (-1) q)
theorem sumP {α : Type} (D : Finset α) (h : Seg → α → ℝ)
    (p : ∀ i, Poly (fun x => h x i)) : Poly (fun x => ∑ i ∈ D, h x i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _
  | @insert a D n ih => simp only [sum_insert n]; exact (p a).plus ih
theorem prodP {α : Type} (D : Finset α) (h : Seg → α → ℝ)
    (p : ∀ i, Poly (fun x => h x i)) : Poly (fun x => ∏ i ∈ D, h x i) := by
  classical
  induction D using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .const _
  | @insert a D n ih => simp only [prod_insert n]; exact (p a).times ih

theorem vanish (p : Poly f) (inf : {x | f x = 0}.Infinite) : ∀ x, f x = 0 := by
  induction p with
  | const c =>
    obtain ⟨a,ha⟩ := inf.nonempty
    exact fun _ => ha
  | step f g _ e ih =>
    obtain ⟨a,ha⟩ := inf.nonempty
    change f a = 0 at ha
    have q : {x | g a x = 0}.Infinite := by
      apply (inf.sdiff (Set.finite_singleton a)).mono
      rintro x ⟨hx,ne⟩
      change f x = 0 at hx
      have k := e a x
      rw [hx,ha,sub_self] at k
      exact (mul_eq_zero.mp k.symm).resolve_left (sub_ne_zero.mpr fun eq => ne (Subtype.ext eq))
    intro x
    specialize e a x
    rwa [ha,sub_zero,ih a q,mul_zero] at e
end Poly

variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I}
namespace W

def mix (w v : W G) (x : Seg) : W G where
  w i j := (1-x.val)*w.w i j + x.val*v.w i j
  nn i j := add_nonneg (mul_nonneg (sub_nonneg.mpr x.property.2) (w.nn i j))
    (mul_nonneg x.property.1 (v.nn i j))
  small i := by
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    rcases x.property.1.eq_or_lt with p | p
    · simpa [← p] using w.small i
    have q := mul_le_mul_of_nonneg_left (w.small i).le (sub_nonneg.mpr x.property.2)
    have r := mul_lt_mul_of_pos_left (v.small i) p
    linarith

def Lines (f : W G → ℝ) := ∀ w v : W G, Poly (fun x => f (mix w v x))
theorem linesC (i j : I) : Lines (G:=G) (fun w => w.c i j) := by
  intro w v
  unfold c
  apply Poly.sumP
  intro z
  apply Poly.times _ (.const _)
  unfold Model.joint
  apply Poly.prodP
  intro l
  simp only [m,mu,mix,div_eq_mul_inv]
  apply Poly.times _ (.const _)
  apply Poly.plus (.const _)
  apply Poly.times (.const _)
  apply Poly.sumP
  intro k
  exact ((((Poly.const 1).minus Poly.idp).times (.const _)).plus
    (Poly.idp.times (.const _))).times (.const _)

theorem linesPart (i j k : I) : Lines (G:=G) (fun w => w.part i j k) :=
  fun w v => (linesC i j w v).minus ((linesC i k w v).times (linesC j k w v))

omit [Fintype I] [DecidableEq I] in
theorem eitherZero {f g : W G → ℝ} (p : Lines f) (q : Lines g)
    (z : ∀ w, f w * g w = 0) : (∀ w, f w = 0) ∨ (∀ w, g w = 0) := by
  by_cases h : ∀ w, f w = 0
  · exact .inl h
  obtain ⟨w,hw⟩ := not_forall.mp h
  right
  intro v
  have inf : ({x | f (mix w v x) = 0} ∪ {x | g (mix w v x) = 0}).Infinite :=
    many.mono fun x _ => mul_eq_zero.mp (z _)
  rcases Set.infinite_union.mp inf with l | r
  · have e : mix w v ⟨0,le_rfl,zero_le_one⟩ = w := by cases w; simp [mix]
    have u := (p w v).vanish l ⟨0,le_rfl,zero_le_one⟩
    exact (hw (by rw [← e]; exact u)).elim
  · have e : mix w v ⟨1,zero_le_one,le_rfl⟩ = v := by cases v; simp [mix]
    have u := (q w v).vanish r ⟨1,zero_le_one,le_rfl⟩
    rw [← e]
    exact u
end W
end

/-! ## Separation forced by a vanishing partial covariance -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G H : Graph I} {x y z t a b : I}

omit [Fintype I] [DecidableEq I] in
theorem acSub (hg : Acyclic G) (h : H.Sub G) : Acyclic H := by
  obtain ⟨r,p⟩ := hg
  exact ⟨r,fun i j e => p i j (h i e)⟩

namespace W
variable (w : W H)
def extend (h : H.Sub G) : W G where
  w i j := if j ∈ H i then w.w i j else 0
  nn i j := by split; exact w.nn i j; exact le_rfl
  small i := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h i)]
    exact w.small i

omit [Fintype I] in
theorem extM (h : H.Sub G) : (w.extend h).m = w.m.lift h := by
  have e : (w.extend h).mu = w.mu := by
    funext i z
    simp only [mu,extend,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (h i)]
  simp only [m,e,Model.lift]

theorem extC (h : H.Sub G) (i j : I) : (w.extend h).c i j = w.c i j := by
  unfold c
  rw [w.extM h]
  rfl

theorem extD (h : H.Sub G) (i j : I) : (w.extend h).d i j = w.d i j := by
  unfold d
  rw [w.extM h]
  rfl

theorem zeroC (hg : Acyclic G) (h : ∀ w : W G, w.c x y = 0) : ¬J G x y := by
  intro j
  exact ((full G).good hg x y).2.2 fullPos j |>.ne' <| h _

end W

theorem Eqn.sub (hv : Eqn G t y a b) (h : H.Sub G) : Eqn H t y a b := by
  intro w
  simpa only [W.part,W.den,W.extC,W.extD] using hv (w.extend h)

omit [Fintype I] in
theorem iso {G : Graph I} {z x : I} (hx : x ≠ z) :
    ¬ J (bar (U G z) {z}) x z := by
  rintro ⟨v,p,q⟩
  exact (p.sub subB).start hx (q.root (mem_singleton_self _))

omit [Fintype I] in
theorem uSub {z : I} (h : H.Sub G) : (U H z).Sub (U G z) := by
  intro i j e
  exact uedge.mpr ⟨h i (uedge.mp e).1,(uedge.mp e).2⟩

omit [Fintype I] in
theorem isoPath (hx : x ≠ z) (p : R (U G z) y x) :
    R (bar (U G z) {z}) y x := by
  apply p.barpath
  intro i hi f g
  exact (g.start hx (mem_singleton.mp hi)).elim

/-- First isolate z to detect common ancestors of x and y. Then allow
incoming edges at z to detect associations induced by conditioning on z. -/
theorem vanishS (hg : Acyclic G) (nx : x ≠ z) (ny : y ≠ z)
    (p : ∀ w : W G, w.part x y z = 0) : S G x y z := by
  have down : ∀ {H : Graph I}, H.Sub G → ∀ w : W H, w.part x y z = 0 := by
    intro H h w
    simpa only [W.part,W.extC] using p (w.extend h)
  have u : Acyclic (U G z) := acSub hg subU
  have h : ¬ J (U G z) x y := by
    have k : (bar (U G z) {z}).Sub G := fun i j e => subU i (subB i e)
    have hk := acSub hg k
    have f : ∀ w : W (bar (U G z) {z}), w.c x y = 0 := by
      intro w
      have h := down k w
      rwa [W.part,(w.good hk x z).2.1 (iso nx),zero_mul,sub_zero] at h
    rintro ⟨v,a,b⟩
    exact W.zeroC hk f ⟨v,isoPath nx a,isoPath ny b⟩
  refine ⟨h,?_⟩
  let w := W.full (U G z)
  have e := down subU w
  rw [W.part,(w.good u x y).2.1 h,zero_sub,neg_eq_zero,mul_eq_zero] at e
  exact e.imp (fun g j => ((w.good u x z).2.2 W.fullPos j).ne' g)
    (fun g j => ((w.good u y z).2.2 W.fullPos j).ne' g)

structure Dist (t y a b : I) : Prop where
  ty : t ≠ y
  ta : t ≠ a
  tb : t ≠ b
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b

theorem Eqn.noPath (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (n : ¬ R G t y) : S G t a b ∨ S G a y t := by
  apply Or.imp (vanishS hg ds.tb ds.ab) (vanishS hg ds.ta.symm ds.ty.symm)
  apply W.eitherZero (W.linesPart t a b) (W.linesPart a y t)
  intro w
  rw [hv w,(w.dSupport hg t y).2.1 n,zero_mul,zero_mul]

/-- Isolate A. The formula gives zero mean, so no directed path from
T to Y can survive. -/
theorem Eqn.med (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b) :
    ¬ R (U G a) t y := by
  intro p
  let H := bar (U G a) {a}
  have k : H.Sub G := fun i j e => subU i (subB i e)
  have hk := acSub hg k
  let w := W.full H
  have m : 0 < w.d t y := (w.dSupport hk t y).2.2 W.fullPos (isoPath ds.ya p)
  have h := hv.sub k w
  rw [W.part, (w.good hk t a).2.1 (iso ds.ta),w.sym a b,
      (w.good hk b a).2.1 (iso ds.ab.symm),mul_zero,sub_zero,zero_mul] at h
  exact (mul_ne_zero (mul_ne_zero m.ne' (w.nonzero hk ds.tb)) (w.nonzero hk ds.ta.symm)) h.symm

theorem Eqn.leftSep (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ta : R G t a) (ay : R G a y) : S (U G t) t a b := by
  have n : ¬ R (U G t) t y := fun p => p.start ds.ty.symm rfl
  have u := hv.sub (subU (z:=t))
  refine (u.noPath (acSub hg subU) ds n).resolve_right fun h => ?_
  have p : R (U G t) a y := by
    rcases ay.splitU t with p|⟨p,_⟩
    · exact p
    exact (ds.ta (ta.anti hg p.up)).elim
  have e : U (U G t) t = U G t := by funext i; ext j; simp [uedge]
  unfold S at h
  rw [e] at h
  exact h.1 p.join

end

/-! ## Consequences of a directed treatment effect -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G H : Graph I} {x y z t a b : I}
omit [Fintype I] in
theorem commuteU (G : Graph I) (a b : I) : U (U G a) b = U (U G b) a := by
  funext i
  ext j
  simp only [uedge]
  tauto

omit [Fintype I] [DecidableEq I] in
theorem R.noRev (p : R G x y) (hg : Acyclic G) (ne : x ≠ y) : ¬R G y x :=
  fun q => ne (p.anti hg q)

theorem Eqn.useA (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) : R G t a ∧ R G a y := by
  obtain ⟨f,g⟩ := (ty.splitU a).resolve_left (hv.med hg ds)
  exact ⟨f.up,g⟩

/-- Cutting outgoing edges at A kills the effect. If this forces
separation of T and A given B, randomizing T makes the first regression
coefficient zero while preserving a directed path to Y. -/
theorem Eqn.rightSep (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) : S (U G a) a y t := by
  have ta := (hv.useA hg ds ty).1
  refine ((hv.sub subU).noPath (acSub hg subU) ds (hv.med hg ds)).resolve_left fun h => ?_
  unfold S at h
  rw [commuteU] at h
  have no : ¬ R (U G b) t a := fun p => h.1 (p.finU.join)
  obtain ⟨tb,ba⟩ := (ta.splitU b).resolve_left no
  have ab := ba.noRev hg ds.ab.symm
  have nt : ¬ R (U G b) a b := fun p => ab p.up
  have n : ¬ J (U G b) a b := by
    rintro ⟨v,f,g⟩
    have j : J (U (U G b) a) t b := (tb.avoid nt).join
    exact (h.2.resolve_left (not_not.mpr j)) ⟨v,f.finU,g.avoid nt⟩
  let H := bar G {t}
  have ah : Acyclic H := acSub hg subB
  have f : ¬ R (U H b) t a := fun p => no (p.sub (uSub subB))
  have g : ¬ J (U H b) b a := fun p => n (p.swap.sub (uSub subB))
  let w := W.full H
  have e := w.through ah (by simp [H,bar] : H t = ∅) b a f g
  have l : w.part t a b = 0 := by rw [W.part,e,w.sym b a,sub_self]
  have d : 0 < w.d t y := (w.dSupport ah t y).2.2 W.fullPos (ty.cutIn)
  have q := hv.sub subB w
  rw [l,zero_mul] at q
  exact (mul_ne_zero (mul_ne_zero d.ne' (w.nonzero ah ds.tb)) (w.nonzero ah ds.ta.symm)) q.symm

theorem Eqn.rootFactor (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) (w : W (bar G {t})) : w.c t y = w.c t a * w.c a y := by
  have h := (hv.rightSep hg ds ty).1
  have med := hv.med hg ds
  apply w.through (acSub hg subB) (by simp [bar])
  · exact fun p => med (p.sub (uSub subB))
  rintro ⟨v,p,q⟩
  have f := p.sub (uSub subB)
  have g := q.sub (uSub subB)
  rcases p.splitU t with l|⟨l,_⟩
  · exact h ⟨v,l.sub (uSub (uSub subB)),g.avoid med⟩
  have e : v = t := (l.up.up).root (mem_singleton_self _)
  subst v
  exact med g

/-- When T reaches B, randomizing T and factoring the correlation
through A forces the partial covariance of A and B given T to vanish. -/
theorem Eqn.branch (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) (tb : R G t b) : ¬J (U G t) a b := by
  let H := bar G {t}
  have ah : Acyclic H := acSub hg subB
  have ay := (hv.useA hg ds ty).2
  have e : ∀ w : W H, w.c a y * (w.c t b * w.part a b t) = 0 := by
    intro w
    have g := hv.sub subB w
    rw [w.rootC ah (by simp [H,bar] : H t = ∅),hv.rootFactor hg ds ty w] at g
    have f : w.part a y t = w.c a y * w.den a t := by
      rw [W.part,w.sym y t,hv.rootFactor hg ds ty w,w.sym t a,W.den]
      ring
    rw [f] at g
    have l : w.part t a b * w.c a y = w.c t a * w.c a y * w.den t b :=
      mul_right_cancel₀ (w.nonzero ah ds.ta.symm) (by rw [mul_assoc]; exact g)
    unfold W.part W.den at *
    rw [w.sym b t,w.sym a t] 
    linarith
  have pc : W.Lines (G:=H) (fun w => w.c t b * w.part a b t) :=
    fun w v => (W.linesC t b w v).times (W.linesPart a b t w v)
  have hp : ∀ w : W H, w.c t b * w.part a b t = 0 := by
    refine (W.eitherZero (W.linesC a y) pc e).resolve_left fun u => W.zeroC ah u ?_
    have q : R H a y := ay.barpath (by
      intro i hi p _
      simp at hi
      subst i
      exact ((hv.useA hg ds ty).1.noRev hg ds.ta p).elim)
    exact q.join
  have q : ∀ w : W H, w.part a b t = 0 :=
    (W.eitherZero (W.linesC t b) (W.linesPart a b t) hp).resolve_left
      fun u => W.zeroC ah u (tb.cutIn).join
  rintro ⟨v,f,g⟩
  exact (vanishS ah ds.ta.symm ds.tb.symm q).1
    ⟨v,f.inUbar ds.ta.symm,g.inUbar ds.tb.symm⟩

end

/-! ## The three alternatives of the criterion -/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G H : Graph I} {x y z t a b : I}

omit [Fintype I] [DecidableEq I] in
theorem J.go (h : J G x y) (p : R G y z) : J G x z := by
  obtain ⟨i,f,g⟩ := h
  exact ⟨i,f,g.thenR p⟩

omit [Fintype I] in
theorem J.avoid (h : J G x z) (n : ¬ R G z x) : J (U G z) x z := by
  obtain ⟨i,f,g⟩ := h
  exact ⟨i,f.avoid n,g.finU⟩

omit [Fintype I] in
theorem S.drop (h : S G x y z) (f : ¬J G y z) : ¬ J G x y := by
  rintro ⟨v,p,q⟩
  have n : ¬R G z y := fun e => f e.join.swap
  have m : ¬R G v z := fun e => f ⟨v,q,e⟩
  exact h.1 ⟨v,(p.splitU z).resolve_right (fun e => m e.1.up),q.avoid n⟩

omit [Fintype I] in
theorem S.block (h : S G x y z) (n : ¬J G x y) (p : J G x z) : ¬ J G y z := by
  intro q
  have f : ¬R G z x := fun e => n (q.go e).swap
  have g : ¬R G z y := fun e => n (p.go e)
  exact (h.2.resolve_left (not_not.mpr (p.avoid f))) (q.avoid g)

theorem Eqn.back (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) (h : ¬ S G y t a) : ¬ J (U G t) t a := by
  have m := hv.med hg ds
  have r := hv.rightSep hg ds ty
  have p : J (U (U G a) t) y t := by
    by_contra k
    apply h
    constructor
    · exact fun j => k (j.avoid m)
    · left
      rintro ⟨v,f,g⟩
      rcases g.splitU t with l|⟨l,_⟩
      · exact r.1 ⟨v,l,f.avoid m⟩
      exact k ⟨v,f.avoid m,l⟩
  have n := r.2.resolve_right (not_not.mpr p)
  rw [commuteU] at n
  have at' : ¬ R (U G t) a t := fun e => (hv.useA hg ds ty).1.noRev hg ds.ta e.up
  rintro ⟨v,f,g⟩
  exact n ⟨v,g.finU,f.avoid at'⟩

theorem Eqn.front (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b)
    (ty : R G t y) (h : ¬ (S G y t a ∧ ¬ R G t b)) :
    (DSep G {b} {t} ∅ ∨ DSep G {a} {b} {t}) ∧
    DSep (bar G {a,t}) {t} {y} ∅ ∧ DSep (U G t) {t} {a} ∅ ∧ DSep (U G a) {a} {y} {t} := by
  obtain ⟨ta,ay⟩ := hv.useA hg ds ty
  have l := hv.leftSep hg ds ta ay
  have k : ¬ J (U G t) t a := by
    by_cases tb : R G t b
    · exact l.drop (hv.branch hg ds ty tb)
    · exact hv.back hg ds ty fun e => h ⟨e,tb⟩
  refine ⟨?_,sep0 ?_,sep0 k,(hv.rightSep hg ds ty).ds ds.ta.symm ds.ty.symm⟩
  · by_cases j : J G b t
    · right
      have u : ¬ J (U G t) a b := by
        by_cases tb : R G t b
        · exact hv.branch hg ds ty tb
        · exact l.block k (j.avoid tb).swap
      exact S.ds ⟨u,.inl fun p => k p.swap⟩ ds.ta.symm ds.tb.symm
    · exact .inl (sep0 j)
  · rintro ⟨v,f,g⟩
    have e := f.root (by simp)
    subst v
    rcases g.splitU a with q | ⟨q,_⟩
    · exact hv.med hg ds (q.sub (uSub subB))
    · exact ds.ta (q.up.root (by simp))

theorem nonanc (p : ¬R G x y) : x ∉ ancestors G {y} := by
  intro h
  obtain ⟨v,f,g⟩ := ancR h
  rw [mem_singleton.mp f] at g
  exact p g

theorem criterion (hv : Eqn G t y a b) (hg : Acyclic G) (ds : Dist t y a b) :
    (t ∉ ancestors G {y} ∧ (DSep G {t} {a} {b} ∨ DSep G {a} {y} {t})) ∨
    ((DSep G {b} {t} ∅ ∨ DSep G {a} {b} {t}) ∧
      DSep (bar G {a,t}) {t} {y} ∅ ∧ DSep (U G t) {t} {a} ∅ ∧ DSep (U G a) {a} {y} {t}) ∨
    (DSep G {y} {t} {a} ∧ t ∉ ancestors G {b} ∧ DSep (U G t) {t} {a} {b}) := by
  by_cases ty : R G t y
  · right
    by_cases e : S G y t a ∧ ¬ R G t b
    · obtain ⟨p,q⟩ := hv.useA hg ds ty
      exact .inr ⟨e.1.ds ds.ya ds.ta,nonanc e.2,(hv.leftSep hg ds p q).ds ds.tb ds.ab⟩
    · exact .inl (hv.front hg ds ty e)
  · exact .inl ⟨nonanc ty,(hv.noPath hg ds ty).imp (fun p => p.ds ds.tb ds.ab)
      (fun q => q.ds ds.ta.symm ds.ty.symm)⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  have ds : Dist (r 0) (r 1) (r 2) (r 3) := by
    constructor <;> apply hr.ne <;> decide
  simpa [C,Crit.Holds,Mut.graph,U] using criterion (validity hg r hr hv) hg ds

end

end IdTheory.Discovered.Shape19

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.C :=
  IdTheory.Discovered.Shape19.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape19.necessary

#print axioms IdTheory.Discovered.Shape19.necessary
