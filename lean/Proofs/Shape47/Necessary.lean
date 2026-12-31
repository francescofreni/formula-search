import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape47

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {A} | {} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] []) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0]))) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-
  We test validity on binary models. With signs in {-1,1}, each node's
  conditional mean is a positive linear combination of parent signs.
  Global sign symmetry makes the three-variable margin a function of
  the pair correlations. Writing c for correlation and D for the mean
  under do(T=+1), validity then implies

    (cTY - DY)(1 - cTB²) = (1 - cTA²)(cTY - cTB cBY).

  This equation must also hold on every subgraph. We use it first with
  edges removed to constrain the directed paths and common ancestors,
  then on the full graph to test whether T can be associated with A.
-/
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ} {G H : Graph (Fin n)} {x y z u v t b a : Fin n}

inductive Goes (G : Graph (Fin n)) (x : Fin n) : Fin n → Prop
| here : Goes G x x
| step {u v : Fin n} : Goes G x u → u ∈ G v → Goes G x v

def Meet (G : Graph (Fin n)) (x y : Fin n) : Prop :=
  ∃ u, Goes G u x ∧ Goes G u y

theorem Goes.trans (p : Goes G x y) (q : Goes G y z) : Goes G x z := by
  induction q with
  | here => exact p
  | step _ e ih => exact ih.step e

theorem Goes.mono (h : Graph.Sub G H) (p : Goes G x y) : Goes H x y := by
  induction p with
  | here => exact .here
  | step _ e ih => exact ih.step (h _ e)

theorem Goes.last (p : Goes G x y) (ne : x ≠ y) :
    ∃ u ∈ G y, Goes G x u := by
  cases p with
  | here => exact False.elim (ne rfl)
  | step q e => exact ⟨_, e, q⟩

theorem Goes.rank {r : Fin n → ℕ} (hr : ∀ i, ∀ j ∈ G i, r j < r i)
    (p : Goes G x y) : r x ≤ r y := by
  induction p with
  | here => exact le_rfl
  | step _ e ih => exact le_trans ih (hr _ _ e).le

theorem Goes.anti (h : Acyclic G) (p : Goes G x y) (q : Goes G y x) : x = y := by
  obtain ⟨r, hr⟩ := h
  by_contra ne
  obtain ⟨u,e,d⟩ := p.last ne
  exact (hr _ _ e).not_ge ((q.trans d).rank hr)

theorem Meet.flip (h : Meet G x y) : Meet G y x :=
  let ⟨u,p,q⟩ := h; ⟨u,q,p⟩

theorem Meet.mono (h : Graph.Sub G H) (p : Meet G x y) : Meet H x y :=
  let ⟨u,d,e⟩ := p; ⟨u,d.mono h,e.mono h⟩

theorem subU (G : Graph (Fin n)) (S : Finset (Fin n)) : Graph.Sub (under G S) G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem subB (G : Graph (Fin n)) (S : Finset (Fin n)) : Graph.Sub (bar G S) G := by
  intro i
  simp only [bar]
  split <;> simp

theorem Goes.splitU (p : Goes G x y) (z : Fin n) :
    Goes (under G {z}) x y ∨ (Goes G x z ∧ Goes G z y) := by
  induction p with
  | here => exact .inl .here
  | @step u v q e ih =>
    by_cases h : u = z
    · subst u; exact .inr ⟨q, Goes.here.step e⟩
    rcases ih with l | ⟨l,r⟩
    · exact .inl (l.step (mem_sdiff.mpr ⟨e,by simpa⟩))
    · exact .inr ⟨l,r.step e⟩

theorem Goes.intoU (h : Acyclic G) (p : Goes G x z) : Goes (under G {z}) x z := by
  cases p with
  | here => exact .here
  | @step u _ q e =>
    have bad : ¬ Goes G z u := by
      obtain ⟨r,hr⟩ := h
      exact fun w => (hr _ _ e).not_ge (w.rank hr)
    exact ((q.splitU z).resolve_right (fun w => bad w.2)).step
      (mem_sdiff.mpr ⟨e,by simp; rintro rfl; exact bad .here⟩)

theorem Goes.outB (h : Acyclic G) (p : Goes G z y) : Goes (bar G {z}) z y := by
  induction p with
  | here => exact .here
  | @step u v q e ih =>
    obtain ⟨r,hr⟩ := h
    have ne : v ≠ z := by
      rintro rfl
      exact (hr _ _ e).not_ge (q.rank hr)
    exact ih.step (by simpa [bar,ne])

theorem Goes.noStart {S : Finset (Fin n)} (p : Goes (under G S) x y)
    (hx : x ∈ S) : x = y := by
  induction p with
  | here => rfl
  | step _ e ih => exact False.elim ((mem_sdiff.mp e).2 (ih ▸ hx))

theorem Goes.noEnd (p : Goes (bar G {y}) x y) : x = y := by
  by_contra h
  obtain ⟨u,e,_⟩ := p.last h
  simp [bar] at e

theorem Goes.toBar (p : Goes (under G {z}) x y) (hy : y ≠ z) : Goes (bar G {z}) x y := by
  induction p with
  | here => exact .here
  | step _ e ih =>
    exact (ih (fun h => (mem_sdiff.mp e).2 (mem_singleton.mpr h))).step
      (by simpa [bar,hy] using (mem_sdiff.mp e).1)

theorem Goes.ofBar (p : Goes (bar G {z}) x y) (hx : x ≠ z) : Goes (under G {z}) x y := by
  induction p with
  | here => exact .here
  | @step u v q e ih =>
    have ne : u ≠ z := by
      rintro rfl
      exact hx q.noEnd
    exact ih.step (mem_sdiff.mpr ⟨subB _ _ _ e,by simpa⟩)

theorem acSub (h : Acyclic G) (s : Graph.Sub H G) : Acyclic H := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun i j e => hr i j (s i e)⟩

theorem ancPath {S : Finset (Fin n)} (h : x ∈ ancestors G S) :
    ∃ y ∈ S, Goes G x y := by
  unfold ancestors at h
  generalize Fintype.card (Fin n) = k at h
  induction k generalizing x with
  | zero => exact ⟨x,h,.here⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [addParents,mem_union,mem_filter,mem_univ,true_and] at h
    rcases h with h | ⟨v,h,e⟩
    · exact ih h
    obtain ⟨u,hu,p⟩ := ih h
    exact ⟨_,hu,(Goes.here.step e).trans p⟩

theorem notAnc (h : ¬ Goes G x y) : x ∉ ancestors G {y} := by
  intro a
  obtain ⟨u,hu,p⟩ := ancPath a
  exact h ((mem_singleton.mp hu) ▸ p)

theorem sepDir {S : Finset (Fin n)} (P : Fin n → Prop) (px : P x) (py : ¬P y)
    (adj : ∀ i j, i ∉ S → j ∉ S → moralAdj G (ancestors G ({x} ∪ {y} ∪ S)) i j →
      P i → P j) : DSepDir G {x} {y} S := by
  let A := ancestors G ({x} ∪ {y} ∪ S)
  have aux : ∀ k, ∀ i ∈ (addNeighbours G A S)^[k] ({x} \ S), i ∉ S ∧ P i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      simp at hi
      exact ⟨hi.2,hi.1.symm ▸ px⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and] at hi
      rcases hi with h | ⟨h,j,hj,e⟩
      · exact ih _ h
      exact ⟨h,adj _ _ (ih _ hj).1 h e (ih _ hj).2⟩
  apply disjoint_left.mpr
  intro i hi hi'
  have e := mem_singleton.mp (mem_sdiff.mp hi').1
  exact py (e ▸ (aux _ _ hi).2)

theorem sepCut {S : Finset (Fin n)} (hx : x ∉ S)
    (no : ¬ Meet (under G S) x y)
    (nz : ∀ z ∈ S, ¬ Meet (under G S) x z) : DSep G {x} {y} S := by
  let P := fun i => Goes (under G S) i x
  let A := ancestors G ({x} ∪ {y} ∪ S)
  have step : ∀ {i c}, i ∉ S → c ∈ A → i ∈ G c → (P i ↔ P c) := by
    intro i c hi hc e
    have ie : Goes (under G S) i c := Goes.here.step (mem_sdiff.mpr ⟨e,hi⟩)
    refine ⟨fun h => ?_,fun h => ie.trans h⟩
    obtain ⟨v,hv,p⟩ := ancPath hc
    have d : Goes (under G S) c v ∨ ∃ w ∈ S, Goes (under G S) c w := by
      clear hv
      induction p with
      | here => exact .inl .here
      | @step u v _ f ih =>
        rcases ih with q|q
        · by_cases hu : u ∈ S
          · exact .inr ⟨u,hu,q⟩
          exact .inl (q.step (mem_sdiff.mpr ⟨f,hu⟩))
        exact .inr q
    rcases d with q|⟨w,hw,q⟩
    · simp only [mem_union,mem_singleton] at hv
      rcases hv with (rfl|rfl)|hw
      · exact q
      · exact False.elim (no ⟨_,h,ie.trans q⟩)
      · exact False.elim (nz _ hw ⟨_,h,ie.trans q⟩)
    exact False.elim (nz _ hw ⟨_,h,ie.trans q⟩)
  have inv : ∀ i j, i ∉ S → j ∉ S → moralAdj G A i j → (P i ↔ P j) := by
    rintro i j hi hj ⟨ai,aj,e|e|⟨c,hc,e,f⟩⟩
    · exact (step hj ai e).symm
    · exact step hi aj e
    · exact (step hi hc e).trans (step hj hc f).symm
  have ny : ¬P y := fun h => no ⟨_,h,.here⟩
  refine ⟨sepDir P .here ny (fun i j hi hj e => (inv i j hi hj e).mp),
    sepDir (fun i => ¬ P i) ny (fun h => h .here) ?_⟩
  intro i j hi hj e
  rw [union_comm ({y} : Finset _) {x}] at e
  exact mt (inv i j hi hj e).mpr

theorem sep0 (h : ¬ Meet G x y) : DSep G {x} {y} ∅ :=
  sepCut (notMem_empty _) (by simpa) (by simp)

theorem sep1 (hx : x ≠ z) (no : ¬ Meet (under G {z}) x y)
    (nz : ¬ Meet (under G {z}) z x) : DSep G {x} {y} {z} :=
  sepCut (by simpa) no (by simp only [mem_singleton,forall_eq]; exact fun h => nz h.flip)

/- Binary models and recursions for their moments. -/

abbrev Bit := Fin 2
abbrev State (n : ℕ) := Fin n → Bit
abbrev Law (n : ℕ) := State n → ℝ

def sgn (v : Bit) : ℝ := if v = 0 then 1 else -1

@[simp] theorem sg0 : sgn 0 = 1 := by simp [sgn]
@[simp] theorem sg1 : sgn 1 = -1 := by simp [sgn]
@[simp] theorem sgSq (u : Bit) : sgn u * sgn u = 1 := by
  unfold sgn; split <;> norm_num

def avg (P f : Law n) := ∑ w, P w * f w

theorem avg_sub (P f g : Law n) :
    avg P (fun w => f w - g w) = avg P f - avg P g := by
  simp [avg,mul_sub,sum_sub_distrib]

theorem avg_sum (P : Law n) (S : Finset (Fin n)) (r : Fin n → ℝ) (f : Fin n → Law n) :
    avg P (fun w => ∑ j ∈ S, r j * f j w) = ∑ j ∈ S, r j * avg P (f j) := by
  simp only [avg,Finset.mul_sum]
  rw [sum_comm]
  simp [mul_left_comm]

-- A centered statistic at a node has mean zero if it ignores later nodes.
theorem centered (hG : Acyclic G)
    (K : Fin n → State n → Bit → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → K i w = K i w')
    (norm : ∀ i w, ∑ v, K i w v = 1)
    (f : Law n)
    (ind : ∀ (i : Fin n), Goes G x i → x ≠ i → ∀ w u,
      f (Function.update w i u) = f w)
    (zero : ∀ w, ∑ u, K x w u * f (Function.update w x u) = 0) :
    avg (fun w => ∏ i, K i w (w i)) f = 0 := by
  classical
  obtain ⟨r,hr⟩ := hG
  let z : State n := fun _ => 0
  have aux : ∀ U : Finset (Fin n), x ∈ U →
      (∑ w ∈ off U z, (∏ i ∈ U, K i w (w i)) * f w) = 0 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hx
      obtain ⟨m,hm,mx⟩ := (U.filter (Goes G x)).exists_max_image r
        ⟨x,mem_filter.mpr ⟨hx,.here⟩⟩
      obtain ⟨mu,pm⟩ := mem_filter.mp hm
      have no : ∀ i ∈ U, m ∉ G i := by
        intro i hi e
        exact (hr _ _ e).not_ge (mx i (mem_filter.mpr ⟨hi,pm.step e⟩))
      have eq : ∀ i ∈ U, ∀ (w : State n) (u : Bit),
          K i (Function.update w m u) = K i w := by
        intro i hi w u
        exact loc _ _ _ fun j e => Function.update_of_ne (by rintro rfl; exact no i hi e) _ _
      have me := notMem_erase m U
      rw [← insert_erase mu, sum_off_insert me]
      have split : ∀ (w : State n) (u : Bit),
          (∏ i ∈ insert m (U.erase m), K i (Function.update w m u) (Function.update w m u i)) =
            K m w u * ∏ i ∈ U.erase m, K i w (w i) := by
        intro w u
        rw [prod_insert me,eq m mu,Function.update_self]
        congr 1
        refine prod_congr rfl fun i hi => ?_
        rw [eq i (mem_of_mem_erase hi),Function.update_of_ne (ne_of_mem_erase hi)]
      simp only [split]
      by_cases e : x = m
      · subst m
        simp only [mul_right_comm (K x _ _) _ (f _),← sum_mul,zero,zero_mul,sum_const_zero]
      · simp only [ind m pm e,mul_assoc,← sum_mul,norm,one_mul]
        exact ih _ (erase_ssubset mu) (mem_erase.mpr ⟨e,hx⟩)
  classical
  simpa [avg,off] using aux univ (mem_univ x)

structure Wt (G : Graph (Fin n)) where
  w : Fin n → Fin n → ℝ
  pos : ∀ i, ∀ j ∈ G i, 0 < w i j
  small : ∀ i, ∑ j ∈ G i, w i j < 1

namespace Wt
variable (W : Wt G)

def drift (i : Fin n) (z : State n) : ℝ := ∑ j ∈ G i, W.w i j * sgn (z j)

def model : Model G (fun _ => Bit) where
  cpt i z v := (1 + sgn v * W.drift i z) / 2
  local_ i z z' h := by
    have e : W.drift i z = W.drift i z' :=
      sum_congr rfl (fun j hj => by rw [h j hj])
    simp [e]
  pos i z v := by
    have bd : - sgn v * W.drift i z ≤ ∑ j ∈ G i, W.w i j := by
      unfold drift
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have := W.pos i j hj
      unfold sgn; split_ifs <;> linarith
    linarith [W.small i]
  norm i z := by simp [Fin.sum_univ_two]; ring

def P : Law n := W.model.joint
def D (t : Fin n) : Law n := W.model.doJoint {t} (fun _ => 0)

def cov (i j : Fin n) := avg W.P (fun z => sgn (z i) * sgn (z j))
def delta (t i : Fin n) := avg (W.D t) (fun z => sgn (z i))

theorem total (hG : Acyclic G) : ∑ z, W.P z = 1 := by
  simpa [Model.doJoint_empty,P] using W.model.sum_doJoint hG ∅ (fun _ => 0)

theorem positive (z : State n) : 0 < W.P z :=
  by unfold P Model.joint; exact prod_pos fun i _ => W.model.pos i z (z i)

theorem meanK (i : Fin n) (z : State n) :
    ∑ u, W.model.cpt i z u * (sgn u - W.drift i z) = 0 := by
  simp [model,Fin.sum_univ_two]; ring

theorem cov_comm (i j : Fin n) : W.cov i j = W.cov j i := by
  simp [cov,mul_comm]

theorem cov_self (hG : Acyclic G) (i : Fin n) : W.cov i i = 1 := by
  simp [cov,avg,W.total hG]

theorem drift_update {i m : Fin n} (hG : Acyclic G) (p : Goes G i m)
    (w : State n) (u : Bit) : W.drift i (Function.update w m u) = W.drift i w := by
  classical
  obtain ⟨r,hr⟩ := hG
  refine sum_congr rfl fun j e => ?_
  have h : j ≠ m := by
    rintro rfl
    exact (hr _ _ e).not_ge (p.rank hr)
  rw [Function.update_of_ne h]

theorem cov_eq (hG : Acyclic G) (h : ¬ Goes G x y) :
    W.cov x y = ∑ j ∈ G x, W.w x j * W.cov j y := by
  let f : Law n := fun w => (sgn (w x) - W.drift x w) * sgn (w y)
  have fe : ∀ i, Goes G x i → ∀ (w : State n) (u : Bit),
      f (Function.update w i u) = (sgn (Function.update w i u x) - W.drift x w) * sgn (w y) := by
    intro i p w u
    have ne : y ≠ i := by rintro rfl; exact h p
    unfold f
    rw [Function.update_of_ne ne,W.drift_update hG p]
  have z : avg W.P f = 0 := by
    apply centered (x := x) hG W.model.cpt W.model.local_ W.model.norm
    · intro i p ne w u
      rw [fe i p,Function.update_of_ne ne]
    · intro w
      simp only [fe x .here,Function.update_self,← mul_assoc,← sum_mul,W.meanK,zero_mul]
  have ef : f = fun w => sgn (w x) * sgn (w y) -
      ∑ j ∈ G x, W.w x j * (sgn (w j) * sgn (w y)) := by
    funext w
    simp [f,drift,sub_mul,sum_mul,mul_assoc]
  rw [ef, avg_sub, avg_sum W.P _ _ (fun j w => sgn (w j) * sgn (w y))] at z
  exact sub_eq_zero.mp z

theorem delta_self (hG : Acyclic G) (i : Fin n) : W.delta i i = 1 := by
  unfold delta avg D
  rw [← W.model.sum_doJoint hG {i} (fun _ => 0)]
  apply sum_congr rfl
  intro z _
  by_cases e : z i = 0
  · simp [e]
  simp [Model.doJoint,e]

theorem delta_eq (hG : Acyclic G) (h : x ≠ t) :
    W.delta t x = ∑ j ∈ G x, W.w x j * W.delta t j := by
  let K := fun i (w : State n) (v : Bit) =>
    if i = t then (if v = 0 then (1:ℝ) else 0) else W.model.cpt i w v
  have e : W.D t = fun w => ∏ i, K i w (w i) := by
    funext w
    rw [← mul_prod_erase _ _ (mem_univ t)]
    have a : (∏ i ∈ univ.erase t, K i w (w i)) =
        ∏ i ∈ univ.erase t, W.model.cpt i w (w i) :=
      prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi)
    rw [a]
    simp [K,D,Model.doJoint,sdiff_singleton_eq_erase,ite_mul]
  have z : avg (W.D t) (fun w => sgn (w x) - W.drift x w) = 0 := by
    rw [e]
    apply centered (x := x) hG K
    · intro i w w' he
      simp [K,W.model.local_ i w w' he]
    · intro i w
      by_cases hi : i = t
      · simp [K,hi]
      simpa [K,hi] using W.model.norm i w
    · intro i p ne w u
      rw [Function.update_of_ne ne,W.drift_update hG p]
    · intro w
      simpa [K,h,W.drift_update hG (Goes.here (G := G) (x := x))] using W.meanK x w
  rw [avg_sub] at z
  unfold drift at z
  rw [avg_sum _ _ _ (fun j w => sgn (w j))] at z
  exact sub_eq_zero.mp z

end Wt

/- Sign symmetry, conditional probabilities and evaluation of F. -/

def opp (i : Bit) : Bit := if i = 0 then 1 else 0

@[simp] theorem opp_sgn (i : Bit) : sgn (opp i) = -sgn i := by
  have : i = 0 ∨ i = 1 := (by decide : ∀ v : Bit, v = 0 ∨ v = 1) _
  rcases this with rfl|rfl <;> simp [opp]

def revS (z : State n) : State n := fun i => opp (z i)

theorem indicator (i j : Bit) : (if i = j then 1 else 0 : ℝ) = (1 + sgn i * sgn j)/2 := by
  have hi : i = 0 ∨ i = 1 := (by decide : ∀ v : Bit, v = 0 ∨ v = 1) _
  have hj : j = 0 ∨ j = 1 := (by decide : ∀ v : Bit, v = 0 ∨ v = 1) _
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num

def hit (S : Finset (Fin n)) (z w : State n) : ℝ := if ∀ i ∈ S, w i = z i then 1 else 0

theorem hit_insert (i : Fin n) (S : Finset (Fin n)) (z w : State n) :
    hit (insert i S) z w = (1 + sgn (w i) * sgn (z i))/2 * hit S z w := by
  rw [← indicator]
  by_cases h : w i = z i <;> simp [hit,h]

namespace Wt
variable (W : Wt G)

theorem paired (S : Finset (Fin n)) (z : State n) :
    marg W.P S z = ∑ w, W.P w * ((hit S z w + hit S z (revS w))/2) := by
  have h : Function.Involutive (@revS n) := by
    intro w
    funext i
    change opp (opp (w i)) = w i
    have aux : ∀ v : Bit, opp (opp v) = v := by decide
    exact aux _
  have hp (w : State n) : W.P (revS w) = W.P w := by
    have dr (i : Fin n) : W.drift i (revS w) = - W.drift i w := by
      simp [drift,revS,sum_neg_distrib]
    unfold P Model.joint
    apply prod_congr rfl
    intro i _
    change (1 + sgn (opp (w i)) * W.drift i (revS w))/2 =
      (1 + sgn (w i) * W.drift i w)/2
    rw [dr,opp_sgn,neg_mul_neg]
  have he := Equiv.sum_comp (Equiv.ofBijective _ h.bijective)
    (fun w => W.P w * hit S z w)
  change ∑ w, W.P (revS w) * hit S z (revS w) = _ at he
  simp only [hp] at he
  simp only [← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,he]
  have id : marg W.P S z = ∑ w, W.P w * hit S z w := by
    simp [marg,hit,sum_filter,mul_ite]
  rw [id]; ring

theorem m1 (hG : Acyclic G) (x : Fin n) (z : State n) :
    marg W.P {x} z = 1 / 2 := by
  rw [W.paired,← W.total hG,sum_div]
  apply sum_congr rfl
  intro w _
  rw [show ({x} : Finset _) = insert x ∅ from rfl,hit_insert,hit_insert]
  simp [hit,revS]; ring

theorem m2 (hG : Acyclic G) (x y : Fin n) (z : State n) :
    marg W.P {x,y} z = (1 + sgn (z x) * sgn (z y) * W.cov x y) / 4 := by
  rw [W.paired,← W.total hG]
  simp only [cov,avg,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro w _
  rw [show ({x,y} : Finset _) = insert x (insert y ∅) from rfl]
  simp only [hit_insert]
  simp [hit,revS]; ring

theorem m3 (hG : Acyclic G) (y t b : Fin n) (z : State n) :
    marg W.P {y,t,b} z = (1 + sgn (z t)*sgn (z b)*W.cov t b +
      sgn (z t)*sgn (z y)*W.cov t y + sgn (z b)*sgn (z y)*W.cov b y)/8 := by
  rw [W.paired,← W.total hG]
  simp only [cov,avg,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro w _
  rw [show ({y,t,b} : Finset _) = insert y (insert t (insert b ∅)) from rfl]
  simp only [hit_insert]
  simp [hit,revS]; ring

theorem mpos (S : Finset (Fin n)) (z : State n) : 0 < marg W.P S z :=
  marg_pos (fun w => (W.positive w).le) S (W.positive z)

theorem lt_one (hG : Acyclic G) (ne : x ≠ y) : W.cov x y < 1 := by
  have h := W.mpos {x,y} (fun i => if i = x then 0 else 1)
  rw [W.m2 hG] at h
  simp [Ne.symm ne] at h
  linarith

theorem c1 (hG : Acyclic G) (x y : Fin n) (z : State n) :
    cond W.P {x} {y} z = (1 + sgn (z x) * sgn (z y) * W.cov x y) / 2 := by
  rw [cond,← insert_eq,W.m1 hG,W.m2 hG]
  ring

theorem c2 (hG : Acyclic G) (y t b : Fin n) (z : State n) :
    cond W.P {y} {t,b} z * (1 - W.cov t b ^ 2) =
      ((1 - W.cov t b ^ 2) + sgn (z y) * (sgn (z t) * (W.cov t y - W.cov t b * W.cov b y) +
        sgn (z b) * (W.cov b y - W.cov t b * W.cov t y))) / 2 := by
  have h := (W.mpos {t,b} z).ne'
  rw [cond,← insert_eq,div_mul_eq_mul_div,div_eq_iff h,W.m2 hG,W.m3 hG]
  have ht : sgn (z t) = 1 ∨ sgn (z t) = -1 := by unfold sgn; split <;> simp
  have hb : sgn (z b) = 1 ∨ sgn (z b) = -1 := by unfold sgn; split <;> simp
  rcases ht with ht|ht <;> rcases hb with hb|hb <;> rw [ht,hb] <;> ring

theorem eff (hG : Acyclic G) (t y : Fin n) :
    W.model.effect t y (fun _ => 0) = (1 + W.delta t y)/2 := by
  have ht : ∑ w, W.D t w = 1 := W.model.sum_doJoint hG _ _
  change marg (W.D t) {y} _ = _
  rw [← ht]
  simp only [marg,delta,avg,sum_filter,← sum_add_distrib,sum_div,mem_singleton,forall_eq]
  apply sum_congr rfl
  intro w _
  unfold sgn
  split <;> ring

end Wt

def form (t y a b : Fin n) : Formula (Fin n) :=
  .sum {a,b} (.mul (.prob a {t}) (.mul (.prob b {t})
    (.sum {t} (.mul (.prob t {a}) (.prob y {t,b})))))

structure Distinct (t y a b : Fin n) : Prop where
  ty : t ≠ y
  ta : t ≠ a
  tb : t ≠ b
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b

theorem expandF (d : Distinct t y a b) (P : Law n) (z : State n) :
    (form t y a b).eval P z =
      ∑ v : Bit, ∑ u : Bit,
        let w := Function.update (Function.update z b v) a u
        cond P {a} {t} w * (cond P {b} {t} w *
          ∑ r : Bit, cond P {t} {a} (Function.update w t r) *
            cond P {y} {t,b} (Function.update w t r)) := by
  have aux : ∀ (i : Fin n) (w : State n) (f : Law n),
      ∑ q ∈ off {i} w, f q = ∑ v : Bit, f (Function.update w i v) := by
    intro i w f
    rw [show ({i} : Finset _) = insert i ∅ from rfl,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
  simp only [form,Formula.eval_sum,Formula.eval_mul,Formula.eval_prob,← off.eq_def]
  rw [sum_off_insert (show a ∉ ({b} : Finset _) by simp [d.ab])]
  simp only [aux]

theorem calcF (p q k l m : ℝ) :
    (∑ v : Bit, ∑ u : Bit,
      (1 + sgn u * p)/2 * ((1 + sgn v * q)/2 *
        ∑ r : Bit, (1 + sgn r * sgn u * p)/2 *
          ((k + (sgn r * l + sgn v * m))/2))) =
    (k + p^2*l + q*m)/2 := by
  simp only [Fin.sum_univ_two,sg0,sg1]
  ring

def Identity (W : Wt G) (t y a b : Fin n) :=
  (W.cov t y - W.delta t y) * (1 - W.cov t b ^ 2) =
    (1 - W.cov t a ^ 2) * (W.cov t y - W.cov t b * W.cov b y)

theorem implied (hG : Acyclic G) (d : Distinct t y a b)
    (hv : Formula.ValidAll G (form t y a b) t y) (W : Wt G) :
    Identity W t y a b := by
  have h : (form t y a b).eval W.P (fun _ => 0) =
      W.model.effect t y (fun _ => 0) := hv (fun _ => 2) W.model _
  rw [expandF d,W.eff hG] at h
  have e := congrArg (fun v => v * (1 - W.cov t b ^ 2)) h
  dsimp only at e
  simp only [sum_mul,mul_assoc,W.c2 hG] at e
  simp only [W.c1 hG,W.cov_comm a t,W.cov_comm b t,Function.update_self,
    Function.update_of_ne d.tb,Function.update_of_ne d.ta,
    Function.update_of_ne d.ab.symm,Function.update_of_ne d.ta.symm,
    Function.update_of_ne d.tb.symm,Function.update_of_ne d.ty.symm,
    Function.update_of_ne d.ya,Function.update_of_ne d.yb,sg0,mul_one,one_mul] at e
  rw [calcF] at e
  unfold Identity
  linarith only [e]

/- Correlation detects common ancestors. The difference between it and
   the interventional mean detects common ancestors after cutting T. -/

theorem parentInd (hG : Acyclic G) (P : Fin n → Prop)
    (step : ∀ i, (∀ j ∈ G i, P j) → P i) (i : Fin n) : P i := by
  obtain ⟨r,hr⟩ := hG
  induction h : r i using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    exact step i fun j e => ih _ (h ▸ hr _ _ e : r j < k) _ rfl

theorem pairInd (hG : Acyclic G) (P : Fin n → Fin n → Prop)
    (diag : ∀ i, P i i) (flip : ∀ i j, P i j → P j i)
    (step : ∀ i j, (¬ Goes G i j) → (∀ k ∈ G i, P k j) → P i j)
    (i j : Fin n) : P i j := by
  obtain ⟨r,hr⟩ := hG
  induction h : r i + r j using Nat.strong_induction_on generalizing i j with
  | ind l ih =>
    by_cases e : i = j
    · subst j; exact diag _
    by_cases p : Goes G i j
    · apply flip
      apply step _ _ (fun q => e (p.anti ⟨r,hr⟩ q))
      intro k hk
      have := hr _ _ hk
      exact ih _ (by omega : r k + r i < l) _ _ rfl
    apply step _ _ p
    intro k hk
    have := hr _ _ hk
    exact ih _ (by omega : r k + r j < l) _ _ rfl

namespace Wt

variable (W : Wt G) (hg : Acyclic G)

include hg in
theorem nn (i j : Fin n) : 0 ≤ W.cov i j := by
  refine pairInd hg (fun i j => 0 ≤ W.cov i j) ?_ ?_ ?_ i j
  · intro k; rw [W.cov_self hg]; exact zero_le_one
  · intro k l; rw [W.cov_comm k l]; exact id
  · intro k l p ih
    rw [W.cov_eq hg p]
    exact sum_nonneg fun u e => mul_nonneg (W.pos k u e).le (ih u e)

include hg in
theorem cov_le (i j : Fin n) : W.cov i j ≤ 1 := by
  by_cases h : i = j
  · subst j; exact (W.cov_self hg i).le
  exact (W.lt_one hg h).le

include hg in
theorem gap (h : x ≠ y) : 0 < 1 - W.cov x y ^ 2 := by
  have l := W.lt_one hg h
  have z := W.nn hg x y
  nlinarith

include hg in
theorem cov_pos (p : Meet G x y) : 0 < W.cov x y := by
  refine pairInd hg (fun i j => Meet G i j → 0 < W.cov i j) ?_ ?_ ?_ x y p
  · intro k _; rw [W.cov_self hg]; exact zero_lt_one
  · intro k l ih q; rw [W.cov_comm]; exact ih q.flip
  · rintro i j h ih ⟨m,pi,pj⟩
    obtain ⟨k,e,q⟩ := pi.last (by rintro rfl; exact h pj)
    rw [W.cov_eq hg h]
    exact sum_pos' (fun u f => mul_nonneg (W.pos i u f).le (W.nn hg _ _))
      ⟨k,e,mul_pos (W.pos _ _ e) (ih k e ⟨_,q,pj⟩)⟩

include hg in
theorem cov_zero (p : ¬ Meet G x y) : W.cov x y = 0 := by
  refine pairInd hg (fun i j => ¬ Meet G i j → W.cov i j = 0) ?_ ?_ ?_ x y p
  · intro k h; exact False.elim (h ⟨k,.here,.here⟩)
  · intro k l ih q; rw [W.cov_comm]; exact ih fun w => q w.flip
  · intro i j h ih q
    rw [W.cov_eq hg h]
    apply sum_eq_zero
    intro k e
    rw [ih k e (by rintro ⟨u,s,d⟩; exact q ⟨_,s.step e,d⟩),mul_zero]

include hg in
theorem d_nn (t i : Fin n) : 0 ≤ W.delta t i := by
  refine parentInd hg (fun i => 0 ≤ W.delta t i) ?_ i
  intro j ih
  by_cases h : j = t
  · subst j; rw [W.delta_self hg]; exact zero_le_one
  rw [W.delta_eq hg h]
  exact sum_nonneg fun k e => mul_nonneg (W.pos j k e).le (ih k e)

include hg in
theorem d_pos (p : Goes G t x) : 0 < W.delta t x := by
  induction p with
  | here => rw [W.delta_self hg]; exact zero_lt_one
  | @step i j _ e ih =>
    by_cases h : j = t
    · subst j; rw [W.delta_self hg]; exact zero_lt_one
    rw [W.delta_eq hg h]
    exact sum_pos' (fun k f => mul_nonneg (W.pos j k f).le (W.d_nn hg t k))
      ⟨i,e,mul_pos (W.pos _ _ e) ih⟩

include hg in
theorem d_zero (p : ¬ Goes G t x) : W.delta t x = 0 := by
  refine parentInd hg (fun i => ¬ Goes G t i → W.delta t i = 0) ?_ x p
  intro i ih q
  rw [W.delta_eq hg (show i ≠ t by rintro rfl; exact q .here)]
  exact sum_eq_zero fun j e => by rw [ih _ e (fun w => q (w.step e)),mul_zero]

include hg in
theorem residual (t i : Fin n) :
    W.delta t i ≤ W.cov t i ∧
      (i ≠ t → Meet (under G {t}) t i → W.delta t i < W.cov t i) := by
  refine parentInd hg (fun i => W.delta t i ≤ W.cov t i ∧
    (i ≠ t → Meet (under G {t}) t i → W.delta t i < W.cov t i)) ?_ i
  intro j ih
  by_cases ne : j = t
  · subst j; simp [W.delta_self hg,W.cov_self hg]
  by_cases p : Goes G t j
  · have no : ¬ Goes G j t := fun q => ne (q.anti hg p)
    rw [W.delta_eq hg ne,W.cov_comm,W.cov_eq hg no]
    have le : ∀ k ∈ G j, W.w j k * W.delta t k ≤ W.w j k * W.cov k t := by
      intro k e
      rw [W.cov_comm]
      exact mul_le_mul_of_nonneg_left (ih k e).1 (W.pos _ _ e).le
    refine ⟨sum_le_sum le,?_⟩
    rintro _ ⟨m,q,d⟩
    have mj : m ≠ j := by rintro rfl; exact no (q.mono (subU _ _))
    obtain ⟨k,e,l⟩ := d.last mj
    obtain ⟨e,nk⟩ := mem_sdiff.mp e
    refine sum_lt_sum le ⟨k,e,?_⟩
    rw [W.cov_comm]
    exact mul_lt_mul_of_pos_left ((ih k e).2 (by simpa using nk) ⟨_,q,l⟩) (W.pos _ _ e)
  rw [W.d_zero hg p]
  exact ⟨W.nn hg _ _,fun _ q => W.cov_pos hg (q.mono (subU _ _))⟩

-- When every common source reaches x only through t, the correlation factors.
include hg in
theorem factor (p : ¬ ∃ k, Goes (under G {t}) k x ∧ Goes G k y) (xt : x ≠ t) :
    W.cov x y = W.delta t x * W.cov t y := by
  refine parentInd hg (fun i => i ≠ t → (¬ ∃ k, Goes (under G {t}) k i ∧ Goes G k y) →
      W.cov i y = W.delta t i * W.cov t y) ?_ x xt p
  intro i ih ne no
  rw [W.cov_eq hg (show ¬ Goes G i y from fun q => no ⟨_,.here,q⟩),
    W.delta_eq hg ne,sum_mul]
  refine sum_congr rfl fun j e => ?_
  rw [mul_assoc]
  by_cases jt : j = t
  · subst j; rw [W.delta_self hg,one_mul]
  rw [ih j e jt (by
    rintro ⟨m,d,q⟩
    exact no ⟨_,d.step (mem_sdiff.mpr ⟨e,by simpa⟩),q⟩)]

include hg in
theorem unbiased (p : ¬ Meet (under G {t}) t x) (xt : x ≠ t) :
    W.cov t x = W.delta t x := by
  rw [W.cov_comm,W.factor hg (t := t) _ xt,W.cov_self hg,mul_one]
  rintro ⟨u,q,l⟩
  exact p ⟨u,l.intoU hg,q⟩

end Wt

/- Scaling the weights incident to a single node lets us distinguish
   its correlations from those supported by paths avoiding it. -/

def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 2)
theorem rate_pos (n : ℕ) : 0 < rate n :=
  div_pos zero_lt_one (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem rate_sum (S : Finset (Fin n)) : ∑ _i ∈ S, rate n < 1 := by
  have le : (S.card : ℝ) ≤ n := by exact_mod_cast (by simpa using card_le_univ S : S.card ≤ n)
  simp only [sum_const,nsmul_eq_mul,rate,← mul_div_assoc,mul_one]
  exact (div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n] : (0:ℝ) < n + 2)).mpr (by linarith)

def uniformW (G : Graph (Fin n)) : Wt G where
  w _ _ := rate n
  pos _ _ _ := rate_pos n
  small _ := rate_sum _

theorem lower (hG : Acyclic G) (sub : Graph.Sub H G) (p : Meet H x y) :
    ∃ c : ℝ, 0 < c ∧ ∀ W : Wt G, (∀ i, ∀ j ∈ H i, W.w i j = rate n) →
      c ≤ W.cov x y := by
  refine pairInd hG (fun i j => Meet H i j →
    ∃ c : ℝ, 0 < c ∧ ∀ W : Wt G, (∀ i, ∀ j ∈ H i, W.w i j = rate n) →
      c ≤ W.cov i j) ?_ ?_ ?_ x y p
  · intro i _
    exact ⟨1,zero_lt_one,fun W _ => (W.cov_self hG _).ge⟩
  · intro i j ih q
    obtain ⟨c,hc,h⟩ := ih q.flip
    exact ⟨c,hc,fun W e => by rw [W.cov_comm]; exact h W e⟩
  · rintro i j h ih ⟨m,pi,pj⟩
    obtain ⟨k,e,q⟩ := pi.last (by rintro rfl; exact h (pj.mono sub))
    obtain ⟨c,hc,w⟩ := ih k (sub _ e) ⟨_,q,pj⟩
    refine ⟨rate n * c,mul_pos (rate_pos _) hc,fun W he => ?_⟩
    rw [W.cov_eq hG h,← he _ _ e]
    exact le_trans (mul_le_mul_of_nonneg_left (w W he) (W.pos _ _ (sub _ e)).le)
      (single_le_sum (f := fun k => W.w i k * W.cov k j)
        (fun l f => mul_nonneg (W.pos i l f).le (W.nn hG _ _)) (sub _ e))

def weakW (G : Graph (Fin n)) (z : Fin n) (c : ℝ) (hc : 0 < c) (le : c ≤ 1) : Wt G where
  w i j := if i = z ∨ j = z then rate n * c else rate n
  pos i j _ := by split; exacts [mul_pos (rate_pos n) hc,rate_pos n]
  small i := by
    apply lt_of_le_of_lt _ (rate_sum (G i))
    apply sum_le_sum
    intro j _
    split
    · simpa using mul_le_mul_of_nonneg_left le (rate_pos n).le
    exact le_rfl

theorem weak_bound (hG : Acyclic G) (z : Fin n) {c : ℝ} (hc : 0 < c) (le : c ≤ 1)
    (ne : x ≠ z) : (weakW G z c hc le).cov z x ≤ c := by
  let W := weakW G z c hc le
  suffices ∀ i j, i ≠ j → (i = z ∨ j = z) → W.cov i j ≤ c from
    this z x ne.symm (.inl rfl)
  refine pairInd hG (fun i j => i ≠ j → (i = z ∨ j = z) → W.cov i j ≤ c) ?_ ?_ ?_
  · intro i h; exact False.elim (h rfl)
  · intro i j ih h e; rw [W.cov_comm]; exact ih h.symm e.symm
  · intro i j p ih _ e
    rw [W.cov_eq hG p]
    have bound : (∑ _k ∈ G i, rate n * c) ≤ c := by
      rw [← sum_mul]
      simpa using mul_le_mul_of_nonneg_right (rate_sum (G i)).le hc.le
    apply le_trans _ bound
    apply sum_le_sum
    intro k hk
    change (if i = z ∨ k = z then rate n * c else rate n) * W.cov k j ≤ _
    split
    · simpa using mul_le_mul_of_nonneg_left (W.cov_le hG k j) (mul_pos (rate_pos n) hc).le
    · next h =>
        have jz := e.resolve_left (not_or.mp h).1
        exact mul_le_mul_of_nonneg_left (ih _ hk (by rw [jz]; exact (not_or.mp h).2)
          (.inr jz)) (rate_pos _).le

theorem contrast (hG : Acyclic G) (xz : x ≠ z) (yz : y ≠ z)
    (p : Meet (under G {z}) x y) :
    ∃ W : Wt G, ∀ i, i ≠ z → W.cov z i < W.cov x y := by
  let H := bar (under G {z}) {z}
  have meet : Meet H x y := by
    obtain ⟨m,px,py⟩ := p
    exact ⟨m,(px.mono (show Graph.Sub (under G {z}) (under (under G {z}) {z}) by
      intro i; simp [under])).toBar xz,
      (py.mono (show Graph.Sub (under G {z}) (under (under G {z}) {z}) by
      intro i; simp [under])).toBar yz⟩
  have sub : Graph.Sub H G := fun i _ e => subU _ _ i (subB _ _ i e)
  obtain ⟨c,hc,h⟩ := lower hG sub meet
  let d := min (c/2) 1
  have hd : 0 < d := lt_min (by linarith) zero_lt_one
  have dl : d ≤ 1 := min_le_right _ _
  have lt : d < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let W := weakW G z d hd dl
  refine ⟨W,fun i ne => lt_of_le_of_lt (weak_bound hG z hd dl ne)
    (lt_of_lt_of_le lt (h W ?_))⟩
  intro i j e
  have iz : i ≠ z := by rintro rfl; simp [H,bar] at e
  have jz : j ≠ z := by simpa using (mem_sdiff.mp (subB _ _ _ e)).2
  simp [W,weakW,iz,jz]

theorem choosePath (hg : Acyclic G) (ab : a ≠ b) (p : Meet G t b) :
    Meet (under G {a}) t b ∨ Meet (under G {b}) t a := by
  by_cases h : Goes G a t
  · rcases h.splitU b with q|⟨q,d⟩
    · exact .inr ⟨a,q,.here⟩
    exact .inl ⟨b,(d.splitU a).resolve_right (fun w => ab (q.anti hg w.1)),.here⟩
  obtain ⟨k,l,r⟩ := p
  have kt : Goes (under G {a}) k t := (l.splitU a).resolve_right (fun w => h w.2)
  rcases r.splitU a with q|⟨q,d⟩
  · exact .inl ⟨k,kt,q⟩
  rcases l.splitU b with f | ⟨_,f⟩
  · exact .inr ⟨k,f,(q.splitU b).resolve_right (fun w => ab (d.anti hg w.2))⟩
  exact False.elim (h (d.trans f))

/- Necessary restrictions obtained by applying the equation on subgraphs. -/

theorem Identity.balance {W : Wt G} (e : Identity W t y a b) :
    W.delta t y * (1 - W.cov t b ^ 2) =
    (1 - W.cov t b ^ 2) * W.cov t a ^ 2 * W.cov t y +
    (1 - W.cov t a ^ 2) * W.cov t b * (W.cov b y - W.cov t b * W.cov t y) := by
  unfold Identity at e
  linarith only [e]

theorem Identity.sink {W : Wt G} (e : Identity W t y a b)
    (hg : Acyclic G) (d : Distinct t y a b) (nt : ¬ Goes G t y)
    (p : Meet G t b) : W.cov b y ≤ W.cov t b * W.cov t y := by
  have h := e.balance
  rw [W.d_zero hg nt,zero_mul] at h
  have z := mul_nonneg (mul_nonneg (W.gap hg d.tb).le (sq_nonneg (W.cov t a))) (W.nn hg t y)
  by_contra! l
  have pos := mul_pos (mul_pos (W.gap hg d.ta) (W.cov_pos hg p)) (sub_pos.mpr l)
  exact (add_pos_of_nonneg_of_pos z pos).ne h

theorem Identity.equal {W : Wt G} (e : Identity W t y a b)
    (hg : Acyclic G) (nt : ¬ Goes G t y) (p : Meet G t y) (q : ¬ Meet G b y) :
    W.cov t a = W.cov t b := by
  unfold Identity at e
  rw [W.d_zero hg nt,W.cov_zero hg q] at e
  have r : W.cov t a ^ 2 = W.cov t b ^ 2 := by
    apply mul_left_cancel₀ (W.cov_pos hg p).ne'
    linarith only [e]
  nlinarith [W.nn hg t a,W.nn hg t b]

def Laws (G : Graph (Fin n)) (t y a b : Fin n) : Prop :=
  ∀ H : Graph (Fin n), Graph.Sub H G → ∀ W : Wt H, Identity W t y a b

theorem Laws.onG (h : Laws G t y a b) (W : Wt G) : Identity W t y a b :=
  h G (fun _ _ e => e) W

theorem Laws.restrict (h : Laws G t y a b) (s : Graph.Sub H G) : Laws H t y a b :=
  fun K f => h K (fun i _ e => s i (f i e))

theorem noBY (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b)
    (nt : ¬ Goes G t y) (p : Meet G t b) : ¬ Meet (under G {t}) b y := by
  intro q
  obtain ⟨W,l⟩ := contrast hg d.tb.symm d.ty.symm q
  have u := (h.onG W).sink hg d nt p
  have v := mul_le_mul_of_nonneg_left (W.cov_le hg t y) (W.nn hg t b)
  rw [mul_one] at v
  exact (l b d.tb.symm).not_ge (u.trans v)

theorem noTY (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b)
    (nt : ¬ Goes G t y) (p : Meet G t b) (q : ¬ Meet G b y) : ¬ Meet G t y := by
  intro r
  rcases choosePath hg d.ab p with w|w
  · obtain ⟨W,l⟩ := contrast hg d.ta d.ab.symm w
    have e := (h.onG W).equal hg nt r q
    rw [W.cov_comm t a] at e
    exact (l t d.ta).ne e
  · obtain ⟨W,l⟩ := contrast hg d.tb d.ab w
    have e := (h.onG W).equal hg nt r q
    rw [W.cov_comm t b] at e
    exact (l t d.tb).ne e.symm

theorem sink_test (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b)
    (p : Meet (under G {t}) t b) :
    (¬ Meet (under G {t}) b y) ∧ (¬ Meet (under G {t}) t y) := by
  have g := acSub hg (subU G {t})
  have u := h.restrict (subU G {t})
  have nt : ¬ Goes (under G {t}) t y := fun q => d.ty (q.noStart (by simp))
  have no := noBY g d u nt p
  rw [show under (under G {t}) {t} = under G {t} by funext i; simp [under]] at no
  exact ⟨no,noTY g d u nt p no⟩

theorem root_meet (root : G t = ∅) (p : Meet G t x) : Goes G t x := by
  obtain ⟨k,h,q⟩ := p
  have e : k = t := by
    by_contra ne
    obtain ⟨j,hj,_⟩ := h.last ne
    simp [root] at hj
  exact e ▸ q

theorem root_back (root : G t = ∅) (ne : t ≠ y) : ¬ Meet (under G {t}) t y := by
  intro p
  have h := root_meet (G := under G {t}) (t := t) (by simp [under,root]) p
  exact ne (h.noStart (by simp))

theorem direct_test (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b) :
    ¬ Goes (bar G {b}) t y := by
  intro p
  let H := bar (bar G {b}) {t}
  have s : Graph.Sub H G := fun i _ e => subB _ _ i (subB _ _ i e)
  have g := acSub hg s
  have path : Goes H t y := p.outB (acSub hg (subB _ _))
  have rt : H t = ∅ := by simp [H,bar]
  have rb : H b = ∅ := by simp [H,bar,d.tb.symm]
  have no : ¬ Meet H t b := by
    intro q
    obtain ⟨k,e,_⟩ := (root_meet rt q).last d.tb
    simp [rb] at e
  let W := uniformW H
  have e := h H s W
  unfold Identity at e
  rw [W.unbiased g (root_back rt d.ty) d.ty.symm,W.cov_zero g no,
    sub_self,zero_mul,zero_mul,sub_zero] at e
  exact (mul_pos (W.gap g d.ta) (W.d_pos g path)).ne e

theorem commBU (G : Graph (Fin n)) (t b : Fin n) :
    bar (under G {b}) {t} = under (bar G {t}) {b} := by
  funext i
  by_cases e : i = t <;> simp [bar,under,e]

theorem medi_test (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b)
    (tb : Goes G t b) (nt : ¬ Goes (under G {b}) t y) :
    ¬ Meet (bar (under G {b}) {t}) b y := by
  let H := bar (under G {b}) {t}
  have s : Graph.Sub H G := fun i _ e => subU _ _ i (subB _ _ i e)
  have g := acSub hg s
  have p : Goes H t b := (tb.intoU hg).outB (acSub hg (subU _ _))
  have q : ¬ Goes H t y := fun l => nt (l.mono (subB _ _))
  have r : ¬ Meet H t y := fun l => q (root_meet (by simp [H,bar]) l)
  intro l
  let W := uniformW H
  have e := (h H s W).balance
  rw [W.cov_zero g r,W.d_zero g q,zero_mul,mul_zero,mul_zero,sub_zero,zero_add] at e
  exact (mul_pos (mul_pos (W.gap g d.ta) (W.cov_pos g ⟨_,.here,p⟩))
    (W.cov_pos g l)).ne e

/- When T reaches B, the restrictions give a factorization that
   determines the residual correlation after accounting for B. -/

def Cross (G : Graph (Fin n)) (t b y : Fin n) :=
  ∀ k, Goes (under G {t}) k b → Goes (under G {b}) k y → False

theorem cross_test (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b)
    (tb : Goes G t b) (nt : ¬ Goes (under G {b}) t y) : Cross G t b y := by
  intro k l r
  have p := (l.toBar d.tb.symm).intoU (acSub hg (subB _ _))
  rw [← commBU] at p
  have q := ((r.splitU t).resolve_right (fun w => nt w.2)).toBar d.ty.symm
  exact medi_test hg d h tb nt ⟨k,p,q⟩

theorem viaT (nt : ¬ Goes G t y) (m : Meet G t y) : Meet (under G {t}) t y := by
  obtain ⟨k,l,r⟩ := m
  have q := (r.splitU t).resolve_right (fun e => nt e.2)
  rcases l.splitU t with u|⟨u,_⟩
  · exact ⟨k,u,q⟩
  -- A path ending at t can be shortened at its first visit.
  suffices ∀ i, Goes G k i → Goes (under G {t}) k i ∨ Goes (under G {t}) k t by
    exact ⟨k,or_self_iff.mp (this _ u),q⟩
  intro i p
  induction p with
  | here => exact .inl .here
  | @step j i _ e ih =>
    rcases ih with w|w
    · by_cases jt : j = t
      · subst j; exact .inr w
      exact .inl (w.step (mem_sdiff.mpr ⟨e,by simpa⟩))
    exact .inr w

theorem sepMedi (d : Distinct t y a b) (no : ¬ Meet (under G {t}) t b)
    (cr : Cross G t b y) : DSep (under G {b}) {b} {y} {t} := by
  have s : Graph.Sub (under (under G {b}) {t}) (under G {t}) := by
    intro i j e
    obtain ⟨e,h⟩ := mem_sdiff.mp e
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,h⟩
  apply sep1 d.tb.symm _ (fun p => no (p.mono s))
  rintro ⟨k,p,q⟩
  exact cr k (p.mono s) (q.mono (subU _ _))

theorem sepLast (d : Distinct t y a b) (nt : ¬ Goes (under G {b}) t y)
    (ny : ¬ Meet (under G {t}) t y) (cr : Cross G t b y) : DSep G {t} {y} {b} := by
  have n : ¬ Meet (under G {b}) t y := by
    intro m
    apply ny
    refine (viaT nt m).mono ?_
    intro i j e
    obtain ⟨e,h⟩ := mem_sdiff.mp e
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,h⟩
  apply DSep.symm
  apply sep1 d.yb (fun m => n m.flip)
  rintro ⟨k,p,q⟩
  rcases p.splitU t with l|⟨l,_⟩
  · apply cr k _ q
    exact l.mono (by
      intro i j e
      obtain ⟨e,h⟩ := mem_sdiff.mp e
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,h⟩)
  exact n ⟨k,l,q⟩

theorem front_eq (hg : Acyclic G) (d : Distinct t y a b) (W : Wt G)
    (tb : Goes G t b) (no : ¬ Meet (under G {t}) t b)
    (nt : ¬ Goes (under G {b}) t y) (cr : Cross G t b y) :
    W.cov t y - W.cov t b * W.cov b y =
    (1 - W.cov t b ^ 2) * (W.cov t y - W.delta t y) := by
  have eq := W.unbiased hg no d.tb.symm
  refine parentInd hg (fun i => (i = b ∨ Goes (under G {b}) i y) →
    W.cov t i - W.cov t b * W.cov b i =
      (1 - W.cov t b ^ 2) * (W.cov t i - W.delta t i)) ?_ y (.inr .here)
  intro i ih l
  by_cases ib : i = b
  · subst i; rw [W.cov_self hg,eq]; ring
  have iy := l.resolve_left ib
  have it : i ≠ t := by rintro rfl; exact nt iy
  by_cases bi : Goes G b i
  · have nb : ¬ Goes G i b := fun q => ib (q.anti hg bi)
    have ni : ¬ Goes G i t := fun q => nb (q.trans tb)
    have lift : ∀ x, (¬ Goes G i x) → W.cov x i = ∑ j ∈ G i, W.w i j * W.cov x j := by
      intro x h
      rw [W.cov_comm,W.cov_eq hg h]
      exact sum_congr rfl fun j _ => by rw [W.cov_comm j x]
    rw [lift t ni,lift b nb,W.delta_eq hg it]
    simp only [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j e
    have h : j = b ∨ Goes (under G {b}) j y := by
      by_cases jb : j = b
      · exact .inl jb
      exact .inr ((Goes.here.step (mem_sdiff.mpr ⟨e,by simpa⟩)).trans iy)
    have w := congrArg (fun s => W.w i j * s) (ih j e h)
    linarith only [w]
  have ni : ¬ Goes G t i := by
    intro p
    exact nt (((p.splitU b).resolve_right (fun w => bi w.2)).trans iy)
  have fact : W.cov b i = W.delta t b * W.cov t i := by
    apply W.factor hg _ d.tb.symm
    rintro ⟨k,p,q⟩
    exact cr k p (((q.splitU b).resolve_right (fun w => bi w.2)).trans iy)
  rw [fact,W.d_zero hg ni,eq]
  ring

theorem needA (hg : Acyclic G) (h : Laws G t y a b) (d : Distinct t y a b)
    (ny : Meet (under G {t}) t y)
    (eq : ∀ W : Wt G, W.cov t y - W.cov t b * W.cov b y =
      (1 - W.cov t b ^ 2) * (W.cov t y - W.delta t y)) : ¬ Meet G t a := by
  intro p
  let W := uniformW G
  have v := h.onG W
  unfold Identity at v
  rw [eq W] at v
  have pos := mul_pos (W.gap hg d.tb)
    (sub_pos.mpr ((W.residual hg t y).2 d.ty.symm ny))
  have o := mul_pos (sq_pos_of_pos (W.cov_pos hg p)) pos
  linarith only [v,o]

/- Assemble the separations and specialize to the given binding. -/

theorem fromLaws (hg : Acyclic G) (d : Distinct t y a b) (h : Laws G t y a b) :
    (DSep G {t} {a} ∅ ∧
      ((t ∉ ancestors G {y} ∧ (DSep G {t} {b} ∅ ∨ DSep G {b} {y} {t})) ∨
       (t ∉ ancestors (bar G {b}) {y} ∧ DSep (under G {t}) {t} {b} ∅ ∧
         DSep (under G {b}) {b} {y} {t}))) ∨
    (DSep G {t} {y} {b} ∧ DSep (under G {t}) {t} {y} ∅) := by
  have nb := direct_test hg d h
  have nt : ¬ Goes (under G {b}) t y := fun p => nb (p.toBar d.yb)
  by_cases back : Meet (under G {t}) t b
  · obtain ⟨by0,ty0⟩ := sink_test hg d h back
    have nd : ¬ Goes G t y := by
      intro p
      obtain ⟨tb,by1⟩ := (p.splitU b).resolve_left nt
      have r := (by1.splitU t).resolve_right (fun e => d.tb (tb.anti hg e.1))
      exact by0 ⟨b,.here,r⟩
    have ty : ¬ Meet G t y := fun m => ty0 (viaT nd m)
    have by2 : ¬ Meet G b y := by
      rintro ⟨k,p,q⟩
      have kt : ¬ Goes G k t := fun e => ty ⟨k,e,q⟩
      exact by0 ⟨k,(p.splitU t).resolve_right (fun e => kt e.1),
        (q.splitU t).resolve_right (fun e => kt e.1)⟩
    right
    exact ⟨(sep1 d.yb (fun m => ty (m.flip.mono (subU _ _)))
      (fun m => by2 (m.mono (subU _ _)))).symm,sep0 ty0⟩
  by_cases tb : Goes G t b
  · have cr := cross_test hg d h tb nt
    by_cases ny : Meet (under G {t}) t y
    · have na := needA hg h d ny (fun W => front_eq hg d W tb back nt cr)
      exact .inl ⟨sep0 na,.inr ⟨notAnc nb,sep0 back,sepMedi d back cr⟩⟩
    exact .inr ⟨sepLast d nt ny cr,sep0 ny⟩
  have nTB : ¬ Meet G t b := fun m => back (viaT tb m)
  have nd : ¬ Goes G t y := fun p => tb ((p.splitU b).resolve_left nt).1
  by_cases ny : Meet (under G {t}) t y
  · have na := needA hg h d ny (by
      intro W
      rw [W.cov_zero hg nTB,W.d_zero hg nd]
      ring)
    exact .inl ⟨sep0 na,.inl ⟨notAnc nd,.inl (sep0 nTB)⟩⟩
  have ty : ¬ Meet G t y := fun m => ny (viaT nd m)
  exact .inr ⟨sep1 d.tb (fun m => ty (m.mono (subU _ _)))
    (fun m => nTB (m.flip.mono (subU _ _))),sep0 ny⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hg r inj hv
  have d : Distinct (r 0) (r 1) (r 2) (r 3) := by
    constructor <;> exact inj.ne (by decide)
  have e : F.map r = form (r 0) (r 1) (r 2) (r 3) := by
    simp [F,form,Formula.map]
  rw [e] at hv
  have h : Laws G (r 0) (r 1) (r 2) (r 3) := by
    intro H s W
    exact implied (acSub hg s) d (fun card => (hv card).anti s) W
  simpa [C,Crit.Holds,Mut.graph] using fromLaws hg d h

end

end IdTheory.Discovered.Shape47

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.C :=
  IdTheory.Discovered.Shape47.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape47.necessary

#print axioms IdTheory.Discovered.Shape47.necessary
