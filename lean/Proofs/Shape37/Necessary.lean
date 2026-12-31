import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape37

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({T} ⊥ {B} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [3] [2]))))))
/-
Validity for all finite models includes all positive binary models. In these
models the formula predicts Y = 1 by averaging the two conditionals given T,B
with a single weight W for B = 1.

The main step is adjustOther. Scale down the probability of T = i at each
parent assignment. The conditionals given T = i stay fixed. Extending the
resulting identity to the endpoint replaces W by P(B = 1 | do(T = j)),
where j is the other bit.

Apply this identity in the graph with outgoing edges of T removed to get
backCuts. If B and Y share an ancestor in this graph, equalW and secondData
also force T to be a nonancestor of B and W to equal P(B = 1). Factoring the
weight error then gives weightCases. Otherwise firstCase applies.
-/
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

variable {n : ℕ} {G H : Graph (Fin n)} {a b t y x z u v : Fin n}

-- Directed reachability and the separation cuts used below.
inductive Path (G : Graph (Fin n)) : Fin n → Fin n → Prop
  | refl (i) : Path G i i
  | step {i j k} : i ∈ G j → Path G j k → Path G i k

theorem Path.trans (h : Path G x y) (k : Path G y z) : Path G x z := by
  induction h with
  | refl => exact k
  | step e _ ih => exact .step e (ih k)

theorem Path.sub (s : G.Sub H) (h : Path G x y) : Path H x y := by
  induction h with
  | refl => exact .refl _
  | step e _ ih => exact .step (s _ e) ih

theorem usub (G : Graph (Fin n)) (z : Fin n) : (under G {z}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem Path.split (h : Path G x y) (z : Fin n) :
    Path (under G {z}) x y ∨ Path (under G {z}) x z := by
  induction h with
  | refl => exact .inl (.refl _)
  | @step i j k e _ ih =>
    by_cases h : i = z
    · exact .inr (h ▸ Path.refl _)
    have m : i ∈ under G {z} j := mem_sdiff.mpr ⟨e, by simpa⟩
    exact ih.imp (.step m) (.step m)

theorem Path.sink (h : Path (under G {z}) z x) : z = x := by
  cases h with
  | refl => rfl
  | step e _ => exact False.elim ((mem_sdiff.mp e).2 (mem_singleton_self _))

theorem Path.rank {r : Fin n → ℕ} (hr : ∀ i, ∀ j ∈ G i, r j < r i)
    (h : Path G x y) : x = y ∨ r x < r y := by
  induction h with
  | refl => exact .inl rfl
  | step e _ ih =>
    right
    exact lt_of_lt_of_le (hr _ _ e) (ih.elim (fun h => le_of_eq (congrArg r h)) le_of_lt)

theorem Path.last (h : Path G x y) (ne : x ≠ y) : ∃ j ∈ G y, Path G x j := by
  induction h with
  | refl => exact (ne rfl).elim
  | @step i j k e _ ih =>
    by_cases hj : j = k
    · subst j; exact ⟨_, e, .refl i⟩
    obtain ⟨v, f, p⟩ := ih hj
    exact ⟨v, f, .step e p⟩

theorem ancPath {S : Finset (Fin n)} (h : x ∈ ancestors G S) :
    ∃ i ∈ S, Path G x i := by
  unfold ancestors at h
  generalize Fintype.card (Fin n) = k at h
  induction k generalizing x with
  | zero => exact ⟨x, h, .refl x⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases mem_union.mp h with h|h
    · exact ih h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨j, hj, e⟩ := h
    obtain ⟨i, hi, p⟩ := ih hj
    exact ⟨i, hi, .step e p⟩

def Meet (G : Graph (Fin n)) (x y : Fin n) := ∃ i, Path G i x ∧ Path G i y

theorem Meet.flip (h : Meet G x y) : Meet G y x := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨i,q,p⟩

theorem Meet.sub (s : G.Sub H) (h : Meet G x y) : Meet H x y := by
  obtain ⟨i,p,q⟩ := h
  exact ⟨i,p.sub s,q.sub s⟩

-- L and R cover the ancestors. Each side contains all parents of its
-- vertices outside S, so no moral edge can cross between sides off S.
theorem sepDirCut {S : Finset (Fin n)} (L R : Fin n → Prop)
    (hx : L x) (hy : R y)
    (dis : ∀ i, L i → R i → False)
    (lc : ∀ i j, i ∈ G j → i ∉ S → L j → L i)
    (rc : ∀ i j, i ∈ G j → i ∉ S → R j → R i)
    (coverS : ∀ i ∈ S, L i ∨ R i) :
    DSepDir G {x} {y} S := by
  let A := ancestors G ({x} ∪ {y} ∪ S)
  have cover : ∀ i ∈ A, L i ∨ R i := by
    intro i hi
    obtain ⟨j,hj,p⟩ := ancPath hi
    have h : L j ∨ R j := by
      simp only [mem_union, mem_singleton] at hj
      rcases hj with (rfl|rfl)|h
      · exact .inl hx
      · exact .inr hy
      · exact coverS _ h
    clear hj hi
    induction p with
    | refl => exact h
    | @step i j k e _ ih =>
      by_cases u : i ∈ S
      · exact coverS _ u
      exact (ih h).imp (lc _ _ e u) (rc _ _ e u)
  have inv : ∀ k : ℕ, ∀ i ∈ (addNeighbours G A S)^[k] ({x} \ S), i ∉ S ∧ L i := by
    intro k
    induction k with
    | zero =>
      intro i hi
      obtain ⟨e,h⟩ := mem_sdiff.mp hi
      exact ⟨h,(mem_singleton.mp e).symm ▸ hx⟩
    | succ k ih =>
      intro j hj
      rw [Function.iterate_succ_apply'] at hj
      rcases mem_union.mp hj with h|h
      · exact ih j h
      simp only [mem_filter, mem_univ, true_and] at h
      obtain ⟨nj,i,hi,_,aj,m⟩ := h
      obtain ⟨ni,li⟩ := ih i hi
      refine ⟨nj, ?_⟩
      rcases m with e|e|⟨c,hc,ic,jc⟩
      · exact lc _ _ e nj li
      · exact (cover _ aj).resolve_right fun r => dis _ li (rc _ _ e ni r)
      · exact lc _ _ jc nj ((cover _ hc).resolve_right fun r => dis _ li (rc _ _ ic ni r))
  apply disjoint_left.mpr
  intro i hi hj
  obtain rfl := mem_singleton.mp (mem_sdiff.mp hj).1
  exact dis _ (inv _ _ hi).2 hy

theorem sepCut {S : Finset (Fin n)} (L R : Fin n → Prop)
    (hx : L x) (hy : R y)
    (dis : ∀ i, L i → R i → False)
    (lc : ∀ i j, i ∈ G j → i ∉ S → L j → L i)
    (rc : ∀ i j, i ∈ G j → i ∉ S → R j → R i)
    (coverS : ∀ i ∈ S, L i ∨ R i) : DSep G {x} {y} S :=
  ⟨sepDirCut L R hx hy dis lc rc coverS,
   sepDirCut R L hy hx (fun i r l => dis i l r) rc lc (fun i h => (coverS i h).symm)⟩

theorem sep0 (h : ¬Meet G x y) : DSep G {x} {y} ∅ :=
  sepCut (fun i => Path G i x) (fun i => Path G i y) (.refl _) (.refl _)
    (fun i p q => h ⟨i,p,q⟩) (fun _ _ e _ => .step e) (fun _ _ e _ => .step e) (by simp)

theorem sep1 (h : ¬Meet (under G {z}) x y) (k : ¬Meet (under G {z}) x z) :
    DSep G {x} {y} {z} :=
  sepCut (fun i => Path (under G {z}) i x)
    (fun i => Path (under G {z}) i y ∨ Path (under G {z}) i z)
    (.refl _) (.inl (.refl _))
    (fun i p q => q.elim (fun r => h ⟨i,p,r⟩) fun r => k ⟨i,p,r⟩)
    (fun _ _ e n => .step (mem_sdiff.mpr ⟨e,n⟩))
    (fun _ _ e n r => r.imp (.step (mem_sdiff.mpr ⟨e,n⟩)) (.step (mem_sdiff.mpr ⟨e,n⟩)))
    (by simp; exact .inr (.inr (.refl _)))
section

-- An elementary polynomial identity principle for lines of tables.
-- Deg d f means that f can be built with degree at most d.
inductive Deg : ℕ → (ℝ → ℝ) → Prop
  | const (d : ℕ) (c : ℝ) : Deg d (fun _ => c)
  | add {d f g} : Deg d f → Deg d g → Deg d (fun x => f x + g x)
  | step {d f} : Deg d f → Deg (d+1) (fun x => x * f x)

variable {d : ℕ} {f g : ℝ → ℝ}

theorem Deg.raise (h : Deg d f) (k : ℕ) : Deg (d+k) f := by
  induction h with
  | const => exact .const _ _
  | add _ _ i j => exact .add i j
  | step _ i => simpa only [Nat.succ_add] using Deg.step i

theorem Deg.scale (h : Deg d f) (c : ℝ) : Deg d (fun x => c * f x) := by
  induction h with
  | const => exact .const _ _
  | add _ _ i j => simp only [mul_add]; exact .add i j
  | @step n f _ i =>
    rw [show (fun x => c * (x * f x)) = (fun x => x * (c * f x)) from
      funext fun _ => mul_left_comm ..]
    exact .step i

theorem Deg.factor (h : Deg d f) (r : ℝ) :
    ∃ k, Deg (d-1) k ∧ ∀ s, f s = f r + (s-r)*k s := by
  induction h with
  | const => exact ⟨_, .const _ 0, by simp⟩
  | add _ _ ih jh =>
    obtain ⟨k,hk,ek⟩ := ih
    obtain ⟨l,hl,el⟩ := jh
    exact ⟨_,.add hk hl,fun s => by dsimp only; rw [ek s,el s]; ring⟩
  | @step m f hf ih =>
    obtain ⟨k,hk,ek⟩ := ih
    have h' : Deg m k := by
      have e : m-1 + (m-(m-1)) = m := by omega
      have a := hk.raise (m-(m-1))
      rwa [e] at a
    refine ⟨_,Deg.add hf (h'.scale r),fun s => ?_⟩
    dsimp only
    rw [ek s]
    ring

theorem Deg.flat (h : Deg d f) (hd : d = 0) (s r : ℝ) : f s = f r := by
  induction h with
  | const => rfl
  | add _ _ i j => dsimp only; rw [i hd,j hd]
  | step => contradiction

theorem Deg.zeros (h : Deg d f) : (∀ x, f x = 0) ∨ {x | f x = 0}.Finite := by
  induction d generalizing f with
  | zero =>
    by_cases e : f 0 = 0
    · exact .inl fun s => (h.flat rfl s 0).trans e
    · exact .inr (Set.finite_empty.subset fun s hs => (e ((h.flat rfl 0 s).trans hs)).elim)
  | succ d ih =>
    by_cases e : ∃ r, f r = 0
    · obtain ⟨r,er⟩ := e
      obtain ⟨k,hk,ek⟩ := h.factor r
      rcases ih hk with a|a
      · exact .inl fun s => by rw [ek s,er,a s]; ring
      · right
        apply (a.insert r).subset
        intro s hs
        change f s = 0 at hs
        rw [ek s,er,zero_add,mul_eq_zero,sub_eq_zero] at hs
        exact hs
    · exact .inr (Set.finite_empty.subset fun s hs => (e ⟨s,hs⟩).elim)

def Poly (f : ℝ → ℝ) := ∃ d, Deg d f

theorem Poly.const (c : ℝ) : Poly (fun _ => c) := ⟨0,.const _ _⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨d,h⟩ := hf
  obtain ⟨e,k⟩ := hg
  exact ⟨d+e,.add (h.raise e) (Nat.add_comm e d ▸ k.raise d)⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨d,h⟩ := hf
  induction h with
  | const d c =>
    obtain ⟨k,hk⟩ := hg
    exact ⟨_,hk.scale c⟩
  | add _ _ i j => simp only [add_mul]; exact i.add j
  | step _ ih =>
    obtain ⟨k,hk⟩ := ih
    simp only [mul_assoc]
    exact ⟨_,.step hk⟩

theorem Poly.sum {α : Type} (S : Finset α) (f : α → ℝ → ℝ) (h : ∀ a, Poly (f a)) :
    Poly (fun x => ∑ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Poly.const _
  | insert a s ha ih => simp only [sum_insert ha]; exact (h a).add ih

theorem Poly.prod {α : Type} (S : Finset α) (f : α → ℝ → ℝ) (h : ∀ a, Poly (f a)) :
    Poly (fun x => ∏ a ∈ S, f a x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Poly.const _
  | insert a s ha ih => simp only [prod_insert ha]; exact (h a).mul ih

theorem many : (Set.Ioo (0:ℝ) 1).Infinite := by
  intro h
  obtain ⟨r,hr,mx⟩ := h.exists_maximalFor id _ ⟨1/2,by constructor <;> norm_num⟩
  obtain ⟨s,a,b⟩ := exists_between hr.2
  exact a.not_ge (mx (show s ∈ Set.Ioo (0:ℝ) 1 from ⟨hr.1.trans a,b⟩) a.le)

theorem Poly.zeros (h : Poly f) : (∀ x, f x = 0) ∨ {x | f x = 0}.Finite :=
  h.elim fun _ hd => hd.zeros

theorem polyZero (hf : Poly f) (h : ∀ s, 0 < s → s < 1 → f s = 0) : ∀ s, f s = 0 :=
  hf.zeros.resolve_right fun k => many (k.subset fun s hs => h s hs.1 hs.2)

end

-- Nonnegative tables allow deterministic endpoints. Only Pos tables
-- are passed to the original validity hypothesis.
abbrev Bit := Fin 2
abbrev State (n : ℕ) := Fin n → Bit
abbrev Event (n : ℕ) := List (Fin n × Bit)

structure Tab (G : Graph (Fin n)) where
  f : Fin n → State n → Bit → ℝ
  loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → f i w = f i w'
  nn : ∀ i w d, 0 ≤ f i w d
  norm : ∀ i w, ∑ d, f i w d = 1

def Pos (M : Tab G) := ∀ i w d, 0 < M.f i w d
def Tab.model (M : Tab G) (h : Pos M) : Model G (fun _ => Bit) :=
  ⟨M.f, M.loc, h, M.norm⟩
def Tab.lift (M : Tab G) (s : G.Sub H) : Tab H :=
  ⟨M.f, fun i w w' e => M.loc i w w' fun j hj => e j (s i hj), M.nn, M.norm⟩

def fit (L : Event n) (w : State n) := ∀ p ∈ L, w p.1 = p.2
instance (L : Event n) (w : State n) : Decidable (fit L w) := by unfold fit; infer_instance
@[simp] theorem fitC (L : Event n) (w : State n) (i : Fin n) (d : Bit) :
    fit ((i,d)::L) w ↔ w i = d ∧ fit L w := by simp [fit]
@[simp] theorem fitN (w : State n) : fit [] w := by simp [fit]

def wt (M : Tab G) (w : State n) := ∏ i, M.f i w (w i)
def p (M : Tab G) (L : Event n) := ∑ w ∈ univ.filter (fit L), wt M w
def q (M : Tab G) (x : Fin n) (L : Event n) := p M ((x,1)::L) / p M L

variable (M : Tab G) {i j d e : Bit} {L : Event n}
theorem pswap : p M ((x,i)::(y,j)::L) = p M ((y,j)::(x,i)::L) := by
  unfold p
  congr 1
  apply filter_congr
  simp [and_left_comm]

theorem qswap : q M z ((x,i)::(y,j)::L) = q M z ((y,j)::(x,i)::L) := by
  unfold q
  rw [pswap M (x:=x) (y:=y)]
  congr 1
  unfold p
  congr 1
  apply filter_congr
  simp [and_left_comm]

theorem part (x : Fin n) (L : Event n) :
    p M ((x,0)::L) + p M ((x,1)::L) = p M L := by
  unfold p
  rw [← sum_filter_add_sum_filter_not (univ.filter (fit L)) (fun w => w x = 0) (wt M)]
  congr 1 <;> apply sum_congr _ (fun _ _ => rfl) <;> ext w <;> simp [and_comm]
  have : w x = 0 ∨ w x = 1 := (by decide : ∀ d : Bit, d = 0 ∨ d = 1) _
  grind

theorem pp (h : Pos M) (hw : ∃ w, fit L w) : 0 < p M L := by
  obtain ⟨w,hw⟩ := hw
  exact sum_pos (fun v _ => prod_pos fun i _ => h _ _ _) ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩

theorem p1 (h : Pos M) (x : Fin n) (d : Bit) : 0 < p M [(x,d)] :=
  pp M h ⟨fun _ => d, by simp⟩

theorem p2 (h : Pos M) (ne : x ≠ y) (d e : Bit) : 0 < p M [(x,d),(y,e)] :=
  pp M h ⟨fun i => if i = x then d else e, by simp [ne.symm]⟩

theorem pnil (ac : Acyclic G) (h : Pos M) : p M [] = 1 := by
  have k := (M.model h).sum_doJoint ac ∅ (fun _ => 0)
  rw [Model.doJoint_empty] at k
  simpa [p,wt,Model.joint,Tab.model] using k

theorem qp (x : Fin n) (nz : p M L ≠ 0) : q M x L * p M L = p M ((x,1)::L) :=
  div_mul_cancel₀ _ nz

theorem total (x y : Fin n) (nz0 : p M ((y,0)::L) ≠ 0) (nz1 : p M ((y,1)::L) ≠ 0) :
    q M x ((y,0)::L) * p M ((y,0)::L) + q M x ((y,1)::L) * p M ((y,1)::L) =
    p M ((x,1)::L) := by
  rw [qp M x nz0, qp M x nz1, pswap M (x:=x), pswap M (x:=x), part]

def mix (N : Tab G) (s : ℝ) (h : s ∈ Set.Icc (0:ℝ) 1) : Tab G where
  f i w d := (1-s)*M.f i w d + s*N.f i w d
  loc i w w' e := by rw [M.loc i w w' e,N.loc i w w' e]
  nn i w d := add_nonneg (mul_nonneg (sub_nonneg.mpr h.2) (M.nn _ _ _)) (mul_nonneg h.1 (N.nn _ _ _))
  norm i w := by simp only [sum_add_distrib, ← mul_sum, M.norm,N.norm]; ring

def fair (G : Graph (Fin n)) : Tab G where
  f _ _ _ := 1/2
  loc _ _ _ _ := rfl
  nn _ _ _ := by norm_num
  norm _ _ := by rw [Fin.sum_univ_two]; norm_num

theorem fairP (G : Graph (Fin n)) : Pos (fair G) := by
  intro i w d
  norm_num [fair]

theorem mixP {N : Tab G} (hM : Pos M) {s : ℝ} {hs : s ∈ Set.Icc (0:ℝ) 1}
    (h : s < 1) : Pos (mix M N s hs) :=
  fun i w d => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (hM i w d))
    (mul_nonneg hs.1 (N.nn i w d))

@[simp] theorem mix0 (N : Tab G) (hs) : mix M N 0 hs = M := by
  cases M; simp [mix]
@[simp] theorem mix1 (N : Tab G) (hs) : mix M N 1 hs = N := by
  cases N; simp [mix]

-- Rational functions along mixtures.  The domain tracks denominators.
def Reg (D : Tab G → Prop) (f : Tab G → ℝ) : Prop :=
  ∀ M N, ∃ u v : ℝ → ℝ, Poly u ∧ Poly v ∧ ∀ s (hs : s ∈ Set.Icc (0:ℝ) 1),
    D (mix M N s hs) → v s ≠ 0 ∧ f (mix M N s hs) = u s / v s

variable {D : Tab G → Prop} {f g : Tab G → ℝ}

theorem rp (L : Event n) : Reg D (fun N => p N L) := by
  intro M N
  let u := fun s : ℝ => ∑ w ∈ univ.filter (fit L),
    ∏ i, ((1-s)*M.f i w (w i) + s*N.f i w (w i))
  have px : Poly (fun s => s) := by
    simpa using (show Poly (fun s => s * 1) from ⟨1, .step (.const 0 1)⟩)
  have pc : Poly (fun s => 1 - s) := by
    simpa only [mul_neg_one,sub_eq_add_neg] using (Poly.const 1).add (px.mul (Poly.const (-1)))
  have hu : Poly u := by
    apply Poly.sum _ (fun w s => ∏ i, ((1-s)*M.f i w (w i) + s*N.f i w (w i)))
    intro w
    apply Poly.prod _ (fun i s => ((1-s)*M.f i w (w i) + s*N.f i w (w i)))
    intro i
    exact (pc.mul (Poly.const _)).add (px.mul (Poly.const _))
  exact ⟨u,_,hu,Poly.const 1,fun _ _ _ => ⟨one_ne_zero,(div_one _).symm⟩⟩

theorem rk (c : ℝ) : Reg D (fun _ => c) := by
  intro M N
  exact ⟨_,_,Poly.const c,Poly.const 1,by simp⟩

theorem Reg.mul (a : Reg D f) (b : Reg D g) : Reg D (fun m => f m * g m) := by
  intro M N
  obtain ⟨u,v,pu,pv,h⟩ := a M N
  obtain ⟨w,z,pw,pz,k⟩ := b M N
  refine ⟨_,_,pu.mul pw,pv.mul pz,fun s hs d => ?_⟩
  obtain ⟨hv,e⟩ := h s hs d
  obtain ⟨hz,l⟩ := k s hs d
  simp only [e,l]
  exact ⟨mul_ne_zero hv hz,div_mul_div_comm ..⟩

theorem Reg.add (a : Reg D f) (b : Reg D g) : Reg D (fun m => f m + g m) := by
  intro M N
  obtain ⟨u,v,pu,pv,h⟩ := a M N
  obtain ⟨w,z,pw,pz,k⟩ := b M N
  refine ⟨_,_,(pu.mul pz).add (pv.mul pw),pv.mul pz,fun s hs d => ?_⟩
  obtain ⟨hv,e⟩ := h s hs d
  obtain ⟨hz,l⟩ := k s hs d
  simp only [e,l]
  exact ⟨mul_ne_zero hv hz,div_add_div _ _ hv hz⟩

theorem Reg.sub (a : Reg D f) (b : Reg D g) : Reg D (fun m => f m - g m) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((rk (-1)).mul b)

theorem rq (x : Fin n) (L : Event n) (h : ∀ N, D N → 0 < p N L) :
    Reg D (fun N => q N x L) := by
  intro M N
  obtain ⟨u,v,pu,pv,a⟩ := rp (D:=D) ((x,1)::L) M N
  obtain ⟨w,z,pw,pz,b⟩ := rp (D:=D) L M N
  refine ⟨_,_,pu.mul pz,pv.mul pw,fun s hs d => ?_⟩
  obtain ⟨hv,e⟩ := a s hs d
  obtain ⟨hz,l⟩ := b s hs d
  have hw := (h _ d).ne'
  dsimp only at e l
  rw [l] at hw
  simp only [q,e,l]
  exact ⟨mul_ne_zero hv (left_ne_zero_of_mul (by simpa only [div_eq_mul_inv] using hw)),
    by simp only [div_eq_mul_inv, mul_inv_rev,inv_inv]; ring⟩

theorem transfer (hf : Reg D f) (hd : ∀ M, Pos M → D M)
    (h : ∀ M, Pos M → f M = 0) (N : Tab G) (dn : D N) : f N = 0 := by
  obtain ⟨u,v,pu,pv,k⟩ := hf (fair G) N
  have hu : ∀ s, u s = 0 := by
    apply polyZero pu
    intro s hs h1
    have hp := mixP (fair G) (N:=N) (hs:=⟨hs.le,h1.le⟩) (fairP _) h1
    obtain ⟨e,l⟩ := k s _ (hd _ hp)
    exact (div_eq_zero_iff.mp (l.symm.trans (h _ hp))).resolve_right e
  have e := k 1 ⟨zero_le_one,le_rfl⟩ (by simpa)
  simpa [hu] using e.2

-- If the product vanishes for every positive table, one factor vanishes
-- identically. Otherwise a line joining two witnesses gives a contradiction.
theorem separate (hf : Reg Pos f) (hg : Reg Pos g)
    (h : ∀ M, Pos M → f M = 0 ∨ g M = 0) :
    (∀ M, Pos M → f M = 0) ∨ (∀ M, Pos M → g M = 0) := by
  by_cases a : ∀ M, Pos M → f M = 0
  · exact .inl a
  push Not at a
  obtain ⟨M,hm,ne⟩ := a
  right
  intro N hn
  obtain ⟨u,v,pu,pv,k⟩ := hf M N
  obtain ⟨w,z,pw,pz,l⟩ := hg M N
  have e : ∀ s, u s*w s = 0 := by
    apply polyZero (pu.mul pw)
    intro s hs h1
    have hp := mixP M (N:=N) (hs:=⟨hs.le,h1.le⟩) hm h1
    obtain ⟨hv,ea⟩ := k s _ hp
    obtain ⟨hz,eb⟩ := l s _ hp
    rw [mul_eq_zero]
    exact (h _ hp).imp (fun i => (div_eq_zero_iff.mp (ea.symm.trans i)).resolve_right hv)
      (fun i => (div_eq_zero_iff.mp (eb.symm.trans i)).resolve_right hz)
  have split : (∀ s, u s = 0) ∨ (∀ s, w s = 0) := by
    rcases pu.zeros with a|a
    · exact .inl a
    rcases pw.zeros with b|b
    · exact .inr b
    exact (many ((a.union b).subset (fun s _ => mul_eq_zero.mp (e s)))).elim
  rcases split with hu|hw
  · apply (ne _).elim
    simpa [hu] using (k 0 ⟨le_rfl,zero_le_one⟩ (by simpa)).2
  · simpa [hw] using (l 1 ⟨zero_le_one,le_rfl⟩ (by simpa)).2

-- The determinant of the unnormalized two-by-two table at event L.
def detP (M : Tab G) (x y : Fin n) (L : Event n) :=
  p M ((x,1)::(y,1)::L)*p M L - p M ((x,1)::L)*p M ((y,1)::L)

theorem rd {D : Tab G → Prop} (x y : Fin n) (L : Event n) :
    Reg D (fun M => detP M x y L) :=
  ((rp _).mul (rp _)).sub ((rp _).mul (rp _))

theorem detQ (M : Tab G) (x y : Fin n) (L : Event n)
    (h0 : p M ((y,0)::L) ≠ 0) (h1 : p M ((y,1)::L) ≠ 0) :
    detP M x y L = 0 ↔ q M x ((y,1)::L) = q M x ((y,0)::L) := by
  unfold detP q
  rw [div_eq_div_iff h1 h0, ← part M y L, ← part M y ((x,1)::L),
      pswap M (x:=y) (i:=0),pswap M (x:=y) (i:=1)]
  constructor <;> intro h <;> linarith

def Indep (G : Graph (Fin n)) (x y : Fin n) (L : Event n) :=
  ∀ M : Tab G, Pos M → detP M x y L = 0

-- A single source sends a bit to every node reachable from it in K.
def send (G K : Graph (Fin n)) (s : K.Sub G) (u : Fin n) : Tab G := by
  classical
  let parent := fun i (h : Path K u i ∧ u ≠ i) => Classical.choose (h.1.last h.2)
  have hp : ∀ i h, parent i h ∈ G i :=
    fun i h => s i (Classical.choose_spec (h.1.last h.2)).1
  exact {
    f := fun i w d => if h : Path K u i ∧ u ≠ i then
      (if w (parent i h) = d then 1 else 0) else 1/2
    loc := by
      intro i w v e
      funext d
      split
      next h => rw [e _ (hp i h)]
      rfl
    nn := by intro i w d; split_ifs <;> norm_num
    norm := by
      intro i w
      by_cases h : Path K u i ∧ u ≠ i
      · simp only [dite_eq_left h]; simp
      · simp only [dite_eq_right h,Fin.sum_univ_two]; norm_num
  }

variable {K : Graph (Fin n)}

theorem send_support (ac : Acyclic G) (s : K.Sub G)
    (w : State n) (hw : wt (send G K s u) w ≠ 0)
    (px : Path K u x) : w x = w u := by
  classical
  obtain ⟨r,hr⟩ := ac
  suffices h : ∀ l i, r i < l → Path K u i → w i = w u from h _ x (Nat.lt_succ_self _) px
  intro l
  induction l with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ l ih =>
    intro i hi p
    by_cases eq : u = i
    · rw [eq]
    let v := Classical.choose (p.last eq)
    have hv := Classical.choose_spec (p.last eq)
    have nz : (send G K s u).f i w (w i) ≠ 0 := fun e => hw (prod_eq_zero (mem_univ i) e)
    have e : w v = w i := by
      by_contra hn
      apply nz
      simp only [send,dite_eq_left (show Path K u i ∧ u ≠ i from ⟨p,eq⟩)]
      exact ite_eq_right hn
    exact e.symm.trans (ih v (lt_of_lt_of_le (hr _ _ (s i hv.1)) (Nat.le_of_lt_succ hi)) hv.2)

theorem send_pos (s : K.Sub G) (d c : Bit) {L : Event n}
    (h : ∀ a ∈ L, Path K u a.1 → d = a.2) (he : ∀ a ∈ L, ¬Path K u a.1 → c = a.2) :
    0 < p (send G K s u) L := by
  classical
  let w : State n := fun i => if Path K u i then d else c
  have hw : fit L w := by
    intro a ha
    by_cases e : Path K u a.1
    · simpa [w,e] using h a ha e
    · simpa [w,e] using he a ha e
  refine sum_pos' (fun v _ => prod_nonneg fun i _ => (send G K s u).nn _ _ _)
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩, prod_pos ?_⟩
  intro i _
  simp only [send]
  split
  next k =>
    have hp := (Classical.choose_spec (k.1.last k.2)).2
    simp [w,hp,k.1]
  norm_num

theorem noSignal (ac : Acyclic G) (s : K.Sub G) {L : Event n}
    (ind : Indep G x y L) (px : Path K u x) (py : Path K u y)
    (c : Bit) (extra : ∀ a ∈ L, ¬Path K u a.1 ∧ c = a.2) : False := by
  let M := send G K s u
  have h := transfer (rd (D:=fun _ : Tab G => True) x y L) (fun _ _ => trivial) ind M trivial
  change detP M x y L = 0 at h
  have pos : ∀ d : Bit, 0 < p M ((x,d)::(y,d)::L) := by
    intro d
    apply send_pos s d c
    · simp only [List.forall_mem_cons, implies_true, true_and]
      exact fun a ha e => ((extra _ ha).1 e).elim
    · simp only [List.forall_mem_cons]
      exact ⟨fun hn => (hn px).elim,fun hn => (hn py).elim,fun a ha _ => (extra _ ha).2⟩
  have zero : ∀ i j : Bit, i ≠ j → p M ((x,i)::(y,j)::L) = 0 := by
    intro i j ne
    apply sum_eq_zero
    intro w hw
    by_contra nz
    have e := (mem_filter.mp hw).2
    simp only [fitC] at e
    exact ne (e.1.symm.trans ((send_support ac s w nz px).trans
      ((send_support ac s w nz py).symm.trans e.2.1)))
  have hz := zero 1 0 (by decide)
  have hz' := zero 0 1 (by decide)
  have a := part M x ((y,1)::L)
  have b := part M x ((y,0)::L)
  have c := part M y ((x,1)::L)
  rw [pswap M (x:=y) (i:=0),pswap M (x:=y) (i:=1)] at c
  unfold detP at h
  rw [← part M y L,← b,← a,← c,hz,hz'] at h
  linarith [mul_pos (pos 1) (pos 0)]

theorem noMeet (ac : Acyclic G) (ind : Indep G x y []) : ¬Meet G x y := by
  rintro ⟨u,px,py⟩
  exact noSignal ac (K:=G) (fun _ => Subset.rfl) ind px py 1 (by simp)

theorem noAvoid {c : Bit} (ac : Acyclic G) (xz : x ≠ z) (yz : y ≠ z) (ind : Indep G x y [(z,c)]) :
    ¬Meet (under G {z}) x y := by
  rintro ⟨u,px,py⟩
  have uz : u ≠ z := by rintro rfl; exact xz px.sink.symm
  let K := bar (under G {z}) {z}
  have keep : ∀ i j, Path (under G {z}) i j → j ≠ z → Path K i j := by
    intro i j h
    induction h with
    | refl => exact fun _ => .refl _
    | @step i j k e p ih =>
      intro hk
      have hj : j ≠ z := by rintro rfl; exact hk p.sink.symm
      exact .step (by simpa [K,bar,hj] using e) (ih hk)
  have s : K.Sub G := by
    intro i
    unfold K bar
    split
    · exact empty_subset _
    · exact usub _ _ i
  have h : ¬Path K u z := by
    intro l
    obtain ⟨j,e,_⟩ := l.last uz
    simp [K,bar] at e
  exact noSignal ac s ind (keep _ _ px xz) (keep _ _ py yz) c (by simp [h])

def force (M : Tab G) (t : Fin n) (i : Bit) : Tab G where
  f j w d := if j = t then (if d = i then 1 else 0) else M.f j w d
  loc j w w' e := by rw [M.loc j _ _ e]
  nn j w d := by split_ifs <;> first | exact M.nn .. | norm_num
  norm j w := by by_cases e : j = t <;> simp [e,M.norm]

def Same (M N : Tab G) (t : Fin n) := ∀ i, i ≠ t → M.f i = N.f i
variable (M : Tab G) {N : Tab G} {L : Event n} {i j : Bit}

theorem sameForce (t : Fin n) (i : Bit) : Same M (force M t i) t := by
  intro j ne
  simp [force,ne]

theorem sameMix (e : Same M N t) (s : ℝ) (hs) : Same M (mix M N s hs) t := by
  intro i ne
  funext w d
  simp only [mix,e i ne]; ring

theorem forceEq (e : Same M N t) (i : Bit) : force M t i = force N t i := by
  have h : (force M t i).f = (force N t i).f := by
    funext j w d
    by_cases hj : j = t
    · simp [force,hj]
    · simp [force,hj,e j hj]
  generalize force M t i = A at *
  generalize force N t i = B at *
  cases A
  cases B
  congr

def rest (M : Tab G) (t : Fin n) (w : State n) :=
  ∏ j ∈ univ \ {t}, M.f j w (w j)

theorem splitWt (t : Fin n) (w : State n) : wt M w = rest M t w * M.f t w (w t) := by
  simpa [wt,rest] using (prod_sdiff (f:=fun j => M.f j w (w j))
    (subset_univ ({t} : Finset (Fin n)))).symm

theorem sameRest (e : Same M N t) (w : State n) : rest M t w = rest N t w := by
  apply prod_congr rfl
  intro j hj
  rw [e j (by simpa using hj)]

theorem forceWt (t : Fin n) (i : Bit) (w : State n) :
    wt (force M t i) w = if w t = i then rest M t w else 0 := by
  rw [splitWt _ t,← sameRest M (sameForce M t i)]
  simp [force,mul_ite]

theorem forceHit (t : Fin n) (i : Bit) (L : Event n) :
    p (force M t i) ((t,i)::L) = p (force M t i) L := by
  simp only [p,sum_filter,fitC,forceWt]
  apply sum_congr rfl
  intro w hw
  split_ifs <;> simp_all

theorem forceMiss (t : Fin n) (ne : i ≠ j) (L : Event n) :
    p (force M t i) ((t,j)::L) = 0 := by
  apply sum_eq_zero
  intro w hw
  have e := (mem_filter.mp hw).2
  rw [forceWt,(fitC ..).mp e |>.1,ite_eq_right ne.symm]

theorem forcePos (h : Pos M) (t : Fin n) (i : Bit) (hw : ∃ w, fit L w ∧ w t = i) :
    0 < p (force M t i) L := by
  obtain ⟨w,hw,ht⟩ := hw
  refine sum_pos' (fun v _ => prod_nonneg fun j _ => (force M t i).nn _ _ _)
    ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩, ?_⟩
  rw [forceWt,ite_eq_left ht]
  exact prod_pos fun _ _ => h _ _ _

theorem mixMass (e : Same M N t) (s : ℝ) (hs) (L : Event n) :
    p (mix M N s hs) L = (1-s)*p M L + s*p N L := by
  simp only [p,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  rw [splitWt _ t,splitWt M t,splitWt N t,← sameRest M e,← sameRest M (sameMix M e s hs)]
  simp only [mix]; ring

-- Eliminate descendants in reverse topological order.
def remMass (M : Tab G) (U : Finset (Fin n)) (L : Event n) :=
  ∑ w ∈ off U (fun _ => (0:Bit)), if fit L w then ∏ i ∈ U, M.f i w (w i) else 0

theorem remAll (L : Event n) : remMass M univ L = p M L := by
  simp [remMass,off,p,wt,sum_filter]

theorem remOne {U : Finset (Fin n)} {m : Fin n} (hm : m ∈ U)
    (hc : ∀ i ∈ U, m ∉ G i) (hl : ∀ a ∈ L, a.1 ≠ m) :
    remMass M U L = remMass M (U.erase m) L := by
  have nu := notMem_erase m U
  unfold remMass
  conv => lhs; rw [← insert_erase hm,sum_off_insert nu]
  refine sum_congr rfl fun w _ => ?_
  let c := if fit L w then ∏ i ∈ U.erase m, M.f i w (w i) else 0
  change _ = c
  conv => rhs; rw [← one_mul c, ← M.norm m w, sum_mul]
  refine sum_congr rfl fun d _ => ?_
  have fe : fit L (Function.update w m d) ↔ fit L w :=
    forall₂_congr fun a ha => by rw [Function.update_of_ne (hl a ha)]
  simp only [fe,c,mul_ite,mul_zero]
  split
  · rw [prod_insert nu,Function.update_self]
    congr 1
    · exact congrFun (M.loc m _ _ fun j hj =>
        Function.update_of_ne (show j ≠ m from fun je => hc m hm (je ▸ hj)) d w) d
    apply prod_congr rfl
    intro i hi
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
    exact congrFun (M.loc i _ _ fun j hj =>
      Function.update_of_ne (show j ≠ m from fun je => hc i (mem_of_mem_erase hi) (je ▸ hj)) d w) _
  · rfl

theorem unchanged (ac : Acyclic G) (e : Same M N t) (hl : ∀ a ∈ L, ¬Path G t a.1) :
    p N L = p M L := by
  obtain ⟨r,hr⟩ := ac
  rw [← remAll,← remAll]
  suffices h : ∀ U, remMass N U L = remMass M U L from h univ
  intro U
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases ht : t ∈ U
    · let S := U.filter (Path G t)
      obtain ⟨m,hm,mx⟩ := S.exists_max_image r ⟨t,mem_filter.mpr ⟨ht,.refl _⟩⟩
      obtain ⟨hu,hp⟩ := mem_filter.mp hm
      have hc : ∀ i ∈ U, m ∉ G i := fun i hi f => (hr _ _ f).not_ge
        (mx _ (mem_filter.mpr ⟨hi,hp.trans (.step f (.refl i))⟩))
      have hn : ∀ a ∈ L, a.1 ≠ m := fun a ha eq => hl a ha (eq.symm ▸ hp)
      rw [remOne N hu hc hn,remOne M hu hc hn]
      exact ih _ (erase_ssubset hu)
    · apply sum_congr rfl
      intro w hw
      split
      · apply prod_congr rfl
        intro i hi
        rw [e i (by rintro rfl; exact ht hi)]
      · rfl

theorem subAc (ac : Acyclic G) (s : H.Sub G) : Acyclic H := by
  obtain ⟨r,h⟩ := ac
  exact ⟨r,fun i j e => h i j (s i e)⟩

theorem rotate (M : Tab G) (x y z : Fin n) (i j d : Bit) :
    p M [(x,i),(y,j),(z,d)] = p M [(z,d),(x,i),(y,j)] := by
  unfold p
  congr 1
  apply filter_congr
  simp [and_comm,and_assoc]

theorem uncouple {u v r s U V R S : ℝ} (h : u*v-r*s = 0) (k : U*V-R*S = 0)
    (l : ((1-1/2)*u+1/2*U)*((1-1/2)*v+1/2*V) -
      ((1-1/2)*r+1/2*R)*((1-1/2)*s+1/2*S) = 0) :
    r*V-R*v = 0 ∨ s*V-S*v = 0 := by
  have a : u*V+U*v-r*S-s*R = 0 := by linarith
  rw [← mul_eq_zero]
  rw [show (r*V-R*v)*(s*V-S*v) = (u*V+U*v-r*S-s*R)*v*V -
    (u*v-r*s)*V^2 - (U*V-R*S)*v^2 by ring,h,k,a]
  ring

-- Remove outgoing edges of Z and mix its table with a point mass.
-- The conditional determinant at Z = 1 vanishes throughout the mixture.
-- Its cross term forces independence between Z and one of the endpoints.
theorem ciCut (ac : Acyclic G) (xz : x ≠ z) (yz : y ≠ z)
    (ind : Indep G x y [(z,1)]) :
    ¬Meet (under G {z}) x y ∧
    (¬Meet (under G {z}) x z ∨ ¬Meet (under G {z}) y z) := by
  have s := usub G z
  have ac' := subAc ac s
  refine ⟨noAvoid ac xz yz ind, ?_⟩
  suffices h : Indep (under G {z}) x z [] ∨ Indep (under G {z}) y z [] from
    h.imp (noMeet ac') (noMeet ac')
  apply separate (rd _ _ _) (rd _ _ _)
  intro M hm
  let N := force M z 1
  have e : Same M N z := sameForce M z 1
  have f : ∀ B : Tab (under G {z}), detP B x y [(z,1)] = 0 := by
    intro B
    exact transfer (rd (D:=fun _ : Tab G => True) x y [(z,1)]) (fun _ _ => trivial)
      ind (B.lift s) trivial
  have fn : ∀ L : Event n, (∀ a ∈ L, a.1 ≠ z) → p N ((z,1)::L) = p M L := by
    intro L h
    rw [forceHit]
    exact unchanged M ac' e (fun a ha p => h a ha p.sink.symm)
  have a := f M
  have b := f N
  have c := f (mix M N (1/2) (by constructor <;> norm_num))
  unfold detP at a b c
  simp only [mixMass M e] at c
  have h0 : p N [(z,1)] = p M [] := fn [] (by simp)
  have hx : p N [(x,1),(z,1)] = p M [(x,1)] := by
    rw [pswap]; exact fn _ (by simp [xz])
  have hy : p N [(y,1),(z,1)] = p M [(y,1)] := by
    rw [pswap]; exact fn _ (by simp [yz])
  have hxy : p N [(x,1),(y,1),(z,1)] = p M [(x,1),(y,1)] := by
    rw [rotate]; exact fn _ (by simp [xz,yz])
  simp only [h0,hx,hy,hxy] at b c
  exact uncouple a b c

theorem ciSep (ac : Acyclic G) (xz : x ≠ z) (yz : y ≠ z)
    (ind : Indep G x y [(z,1)]) : DSep G {x} {y} {z} := by
  obtain ⟨h,k⟩ := ciCut ac xz yz ind
  exact k.elim (sep1 h) (fun e => (sep1 (fun m => h m.flip) e).symm)

-- Express the nested formula and intervention using binary event masses.
def avg (a b u : ℝ) := a*(1-u)+b*u
def W (M : Tab G) (t a b : Fin n) :=
  ∑ d : Bit, p M [(a,d)] * ∑ i : Bit, p M [(t,i)] * q M b [(t,i),(a,d)]
def predict (M : Tab G) (t b y : Fin n) (i : Bit) (u : ℝ) :=
  avg (q M y [(t,i),(b,0)]) (q M y [(t,i),(b,1)]) u
def Good (G : Graph (Fin n)) (t a b y : Fin n) :=
  ∀ M : Tab G, Pos M → ∀ i : Bit,
    predict M t b y i (W M t a b) = p (force M t i) [(y,1)]

structure Diff (t a b y : Fin n) : Prop where
  ta : t ≠ a
  tb : t ≠ b
  ty' : t ≠ y
  ab : a ≠ b
  ay : a ≠ y
  by' : b ≠ y

variable (M : Tab G)

theorem m1 (w : State n) (x : Fin n) :
    marg (wt M) {x} w = p M [(x,w x)] := by
  simp [marg,p]

theorem m2 (w : State n) (x y : Fin n) :
    marg (wt M) {x,y} w = p M [(x,w x),(y,w y)] := by
  simp [marg,p]

theorem m3 (w : State n) (x y z : Fin n) :
    marg (wt M) {x,y,z} w = p M [(x,w x),(y,w y),(z,w z)] := by
  simp [marg,p]

theorem c1 (ac : Acyclic G) (hm : Pos M) (w : State n) (x : Fin n) :
    IdTheory.cond (wt M) {x} ∅ w = p M [(x,w x)] := by
  have h : marg (wt M) ∅ w = p M [] := by simp [marg,p]
  simp [IdTheory.cond,h,pnil M ac hm,m1]

theorem c3 (w : State n) (x y z : Fin n) :
    IdTheory.cond (wt M) {x} {y,z} w =
    p M [(x,w x),(y,w y),(z,w z)] / p M [(y,w y),(z,w z)] := by
  simp only [IdTheory.cond,← insert_eq,m2,m3]

theorem sumOff (w : State n) (x : Fin n) (f : State n → ℝ) :
    ∑ u ∈ off {x} w, f u = ∑ i : Bit, f (Function.update w x i) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]

theorem inner (ac : Acyclic G) (hm : Pos M) (h : Diff t a b y) (w : State n) :
    ∑ u ∈ off {t} w, IdTheory.cond (wt M) {b} {t,a} u *
      IdTheory.cond (wt M) {t} ∅ u =
    ∑ i : Bit, p M [(t,i)] * (p M [(b,w b),(t,i),(a,w a)] / p M [(t,i),(a,w a)]) := by
  rw [sumOff]
  apply sum_congr rfl
  intro i hi
  rw [c1 M ac hm,c3,Function.update_self,Function.update_of_ne h.ta.symm,
    Function.update_of_ne h.tb.symm,mul_comm]

theorem recoverZero (hm : Pos M) (ta : t ≠ a) (b : Fin n) (i d : Bit) :
    p M [(b,0),(t,i),(a,d)] / p M [(t,i),(a,d)] = 1 - q M b [(t,i),(a,d)] := by
  unfold q
  rw [eq_sub_iff_add_eq,← add_div,part,div_self (p2 _ hm ta i d).ne']

theorem evalBody (ac : Acyclic G) (hm : Pos M) (h : Diff t a b y) (w : State n)
    (hw : w y = 1) :
    ∑ u ∈ off {a,b} w, IdTheory.cond (wt M) {a} ∅ u *
      (IdTheory.cond (wt M) {y} {t,b} u *
        ∑ v ∈ off {t} u, IdTheory.cond (wt M) {b} {t,a} v *
          IdTheory.cond (wt M) {t} ∅ v) =
      predict M t b y (w t) (W M t a b) := by
  rw [sum_off_insert (show a ∉ ({b} : Finset (Fin n)) by simp [h.ab]),
      sumOff]
  simp only [inner M ac hm h]
  simp only [c1 M ac hm,c3,Function.update_self,
    Function.update_of_ne h.ab.symm,Function.update_of_ne h.ta,Function.update_of_ne h.tb,
    Function.update_of_ne h.ay.symm,Function.update_of_ne h.by'.symm,hw]
  simp only [Fin.sum_univ_two,recoverZero M hm h.ta,W,predict,avg,q]
  have a0 : p M [(a,0)] = 1-p M [(a,1)] := by linarith [part M a [],pnil M ac hm]
  have t0 : p M [(t,0)] = 1-p M [(t,1)] := by linarith [part M t [],pnil M ac hm]
  rw [a0,t0]
  ring

theorem evalEffect (hm : Pos M) (w : State n) (hw : w y = 1) (t : Fin n) :
    (M.model hm).effect t y w = p (force M t (w t)) [(y,1)] := by
  have e : (M.model hm).doJoint {t} w = wt (force M t (w t)) := by
    funext v
    simp [Model.doJoint,Tab.model,forceWt,rest]
  rw [Model.effect,e,m1,hw]

theorem goodOf {r : Fin 4 → Fin n} (ac : Acyclic G) (h : Diff (r 0) (r 2) (r 3) (r 1))
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) : Good G (r 0) (r 2) (r 3) (r 1) := by
  intro M hm i
  let w : State n := fun j => if j = r 0 then i else 1
  have hy : w (r 1) = 1 := by simp [w,h.ty'.symm]
  have e := hv (fun _ => 2) (M.model hm) w
  rw [evalEffect M hm w hy] at e
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,
    Formula.eval_sum,Formula.eval_mul,Formula.eval_prob] at e
  have f := (evalBody M ac hm h w hy).symm.trans e
  rw [show w (r 0) = i by simp [w]] at f
  exact f

theorem Good.sub (g : Good G t a b y) (s : H.Sub G) : Good H t a b y := by
  intro N hn i
  have e := g (N.lift s) hn i
  exact e

theorem Tab.extF {M N : Tab G} (h : M.f = N.f) : M = N := by
  cases M; cases N; congr

theorem rForce {D : Tab G → Prop} (t : Fin n) (d : Bit) (L : Event n) :
    Reg D (fun M => p (force M t d) L) := by
  intro M N
  obtain ⟨u,v,pu,pv,e⟩ := rp (D:=fun _ : Tab G => True) L (force M t d) (force N t d)
  refine ⟨u,v,pu,pv,fun s hs _ => ?_⟩
  have h : force (mix M N s hs) t d = mix (force M t d) (force N t d) s hs := by
    apply Tab.extF
    funext j w i
    by_cases hj : j = t
    · simp only [force,mix,ite_eq_left hj]; ring
    · simp [mix,force,hj]
  dsimp only
  rw [h]
  exact e s hs trivial

theorem regW (ta : t ≠ a) (b : Fin n) :
    Reg (G:=G) Pos (fun M => W M t a b) := by
  simp only [W,Fin.sum_univ_two]
  have k (d : Bit) := (rp (D:=@Pos n G) [(a,d)]).mul
    (((rp [(t,0)]).mul (rq b [(t,0),(a,d)] (fun N h => p2 N h ta 0 d))).add
     ((rp [(t,1)]).mul (rq b [(t,1),(a,d)] (fun N h => p2 N h ta 1 d))))
  exact (k 0).add (k 1)

theorem atEnd {D : Tab G → Prop} {f : Tab G → ℝ} (reg : Reg D f)
    (M N : Tab G) (dn : D N)
    (h : ∀ s (hs : s ∈ Set.Icc (0:ℝ) 1), s < 1 →
      D (mix M N s hs) ∧ f (mix M N s hs) = 0) : f N = 0 := by
  obtain ⟨u,v,pu,pv,k⟩ := reg M N
  have hu : ∀ s, u s = 0 := by
    apply polyZero pu
    intro s hs h1
    obtain ⟨d,e⟩ := h s ⟨hs.le,h1.le⟩ h1
    obtain ⟨a,b⟩ := k s _ d
    exact (div_eq_zero_iff.mp (b.symm.trans e)).resolve_right a
  simpa [hu] using (k 1 ⟨zero_le_one,le_rfl⟩ (by simpa)).2

variable (M : Tab G) {i j : Bit}

theorem scaledQ (ne : j ≠ i) (s : ℝ) (hs) (h : s < 1)
    (t x : Fin n) (L : Event n) :
    q (mix M (force M t j) s hs) x ((t,i)::L) = q M x ((t,i)::L) := by
  unfold q
  rw [pswap _ (x:=x),pswap M (x:=x)]
  simp only [mixMass M (sameForce M t j),forceMiss M t ne,mul_zero,add_zero]
  exact mul_div_mul_left _ _ (sub_pos.mpr h).ne'

theorem sumTwo (ne : j ≠ i) (f : Bit → ℝ) : ∑ k, f k = f i + f j := by
  rw [Fin.sum_univ_two]
  have e : ∀ k : Bit, k = 0 ∨ k = 1 := by decide
  rcases e i with rfl|rfl <;> rcases e j with rfl|rfl <;> first | exact (ne rfl).elim | ring

-- Hold the conditional for i fixed as its treatment mass goes to zero.
def scaledW (M : Tab G) (t a b : Fin n) (i j : Bit) (N : Tab G) :=
  ∑ d : Bit, p N [(a,d)] * (p N [(t,i)] * q M b [(t,i),(a,d)] +
    p N [(t,j)] * q N b [(t,j),(a,d)])

theorem scaledWEq (ne : j ≠ i) (s : ℝ) (hs) (h : s < 1)
    (t a b : Fin n) :
    scaledW M t a b i j (mix M (force M t j) s hs) =
    W (mix M (force M t j) s hs) t a b := by
  apply sum_congr rfl
  intro d hd
  rw [sumTwo ne,scaledQ M ne s hs h]

theorem forceNorm (ac : Acyclic G) (t : Fin n) (j : Bit) :
    p (force M t j) [] = 1 := by
  exact transfer ((rp (D:=fun _ : Tab G => True) []).sub (rk 1)) (fun _ _ => trivial)
    (fun N hn => sub_eq_zero.mpr (pnil N ac hn)) (force M t j) trivial |> sub_eq_zero.mp

theorem scaledEnd (ac : Acyclic G) (ne : j ≠ i)
    (dn : ∀ d, 0 < p (force M t j) [(t,j),(a,d)]) (b : Fin n) :
    scaledW M t a b i j (force M t j) = p (force M t j) [(b,1)] := by
  have h (d : Bit) : 0 < p (force M t j) [(a,d)] := by simpa only [forceHit] using dn d
  have e (d : Bit) : q (force M t j) b [(t,j),(a,d)] = q (force M t j) b [(a,d)] := by
    unfold q
    rw [pswap _ (x:=b),forceHit,forceHit]
  simp only [scaledW,forceMiss M t ne,forceHit,forceNorm M ac,zero_mul,one_mul,zero_add,
    e,Fin.sum_univ_two]
  rw [mul_comm,mul_comm (p _ [(a,1)])]
  exact total _ b a (h 0).ne' (h 1).ne'

theorem adjustOther (ac : Acyclic G) (hm : Pos M) (h : Diff t a b y)
    (g : Good G t a b y) (ne : j ≠ i) :
    predict M t b y i (p (force M t j) [(b,1)]) = p (force M t i) [(y,1)] := by
  let N := force M t j
  let D := fun B : Tab G => ∀ d, 0 < p B [(t,j),(a,d)]
  have dn : D N := by
    intro d
    apply forcePos M hm
    exact ⟨fun k => if k = t then j else d,by simp [h.ta.symm]⟩
  rw [← scaledEnd M ac ne dn b,← sub_eq_zero]
  have k : Reg D (scaledW M t a b i j) := by
    have l (d : Bit) := (rp (D:=D) [(a,d)]).mul
      (((rp [(t,i)]).mul (rk (q M b [(t,i),(a,d)]))).add
        ((rp [(t,j)]).mul (rq b [(t,j),(a,d)] (fun N hn => hn d))))
    unfold scaledW
    simp only [Fin.sum_univ_two]
    exact (l 0).add (l 1)
  have r : Reg D (fun B => predict M t b y i (scaledW M t a b i j B) -
      p (force M t i) [(y,1)]) :=
    (((rk _).mul ((rk 1).sub k)).add ((rk _).mul k)).sub (rk _)
  apply atEnd r M N dn
  intro s hs lt
  have pos := mixP M (N:=N) (hs:=hs) hm lt
  refine ⟨fun d => p2 _ pos h.ta j d,sub_eq_zero.mpr ?_⟩
  have e := g _ pos i
  have sf : Same M N t := sameForce M t j
  rw [← forceEq M (sameMix M sf s hs) i] at e
  unfold N at *
  rw [scaledWEq M ne s hs lt]
  unfold predict at *
  rw [scaledQ M ne s hs lt,scaledQ M ne s hs lt] at e
  exact e

-- Unless Y is always independent of B at T = i, the affine prediction
-- identifies its weight. A common ancestor rules out that independence.
theorem equalW (ac : Acyclic G) (h : Diff t a b y) (g : Good G t a b y)
    (meet : Meet (under G {t}) b y) {i j : Bit} (ne : j ≠ i) :
    ∀ M : Tab G, Pos M → W M t a b = p (force M t j) [(b,1)] := by
  have reg := (regW (G:=G) h.ta b).sub (rForce t j [(b,1)])
  have k : Indep G y b [(t,i)] ∨
      (∀ M : Tab G, Pos M → W M t a b - p (force M t j) [(b,1)] = 0) := by
    apply separate (rd y b [(t,i)]) reg
    intro M hm
    have e := (g M hm i).trans (adjustOther M ac hm h g ne).symm
    unfold predict avg at e
    have e' : (q M y [(t,i),(b,1)]-q M y [(t,i),(b,0)]) *
        (W M t a b-p (force M t j) [(b,1)]) = 0 := by linarith
    refine (mul_eq_zero.mp e').imp (fun r => ?_) id
    rw [detQ M y b [(t,i)] (p2 M hm h.tb.symm 0 i).ne' (p2 M hm h.tb.symm 1 i).ne',
      qswap M (x:=b) (i:=1), qswap M (x:=b) (i:=0)]
    exact sub_eq_zero.mp r
  rcases k with k|k
  · exact (noAvoid ac h.ty'.symm h.tb.symm k meet.flip).elim
  · exact fun M hm => sub_eq_zero.mp (k M hm)

theorem barSub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  · exact Subset.rfl

theorem sourceQ (ac : Acyclic G) (M : Tab (bar G {t})) (hm : Pos M)
    (b : Fin n) (i : Bit) :
    q M b [(t,i)] = p (force M t i) [(b,1)] := by
  let c := M.f t (fun _ => 0) i
  have h (L : Event n) : p M ((t,i)::L) = c * p (force M t i) L := by
    rw [← forceHit M t i L]
    simp only [p,mul_sum]
    apply sum_congr rfl
    intro w hw
    have e := ((fitC ..).mp (mem_filter.mp hw).2).1
    rw [splitWt M t,forceWt,ite_eq_left e,e,M.loc t w (fun _ => 0) (by simp [bar]),mul_comm]
  unfold q
  rw [pswap M,h,h,forceNorm M (subAc ac (barSub G t)),mul_one,mul_div_cancel_left₀]
  exact (hm _ _ _).ne'

theorem rootPath (ac : Acyclic G) (p : Path G t b) : Path (bar G {t}) t b := by
  obtain ⟨r,hr⟩ := ac
  suffices h : ∀ i, Path G i b → r t ≤ r i → Path (bar G {t}) i b from h t p le_rfl
  clear p
  intro i q
  induction q with
  | refl => exact fun _ => .refl _
  | @step i j k e _ ih =>
    intro hi
    have lt := lt_of_le_of_lt hi (hr j i e)
    have ne : j ≠ t := fun h => lt.ne (congrArg r h.symm)
    exact .step (j:=j) (by simpa [bar,ne] using e) (ih lt.le)

def Weights (G : Graph (Fin n)) (t a b : Fin n) :=
  ∀ M : Tab G, Pos M → W M t a b = p M [(b,1)]

theorem secondData (ac : Acyclic G) (h : Diff t a b y) (g : Good G t a b y)
    (meet : Meet (under G {t}) b y) :
    ¬ Path G t b ∧ Weights G t a b := by
  have ew := equalW ac h g meet (j:=0) (i:=1) (by decide)
  have ew' := equalW ac h g meet (j:=1) (i:=0) (by decide)
  have k : Indep (bar G {t}) b t [] := by
    intro M hm
    rw [detQ M b t [] (p1 M hm t 0).ne' (p1 M hm t 1).ne',sourceQ ac M hm, sourceQ ac M hm]
    exact (ew' (M.lift (barSub G t)) hm).symm.trans (ew (M.lift (barSub G t)) hm)
  have nt : ¬Path G t b := fun p =>
    noMeet (subAc ac (barSub G t)) k ⟨t,rootPath ac p,.refl _⟩
  refine ⟨nt,fun M hm => (ew M hm).trans ?_⟩
  exact unchanged M ac (sameForce M t 0) (by simp [nt])

def Adj (G : Graph (Fin n)) (t b y : Fin n) :=
  ∀ M : Tab G, Pos M → ∀ i, predict M t b y i (p M [(b,1)]) = p M [(y,1)]

theorem adjSink (ac : Acyclic G) (h : Diff t a b y) (g : Good G t a b y) :
    Adj (under G {t}) t b y := by
  have s := usub G t
  have k := subAc ac s
  intro M hm i
  obtain ⟨j,ne⟩ : ∃ j : Bit, j ≠ i := (by decide : ∀ i : Bit, ∃ j : Bit, j ≠ i) i
  have e := adjustOther M k hm h (g.sub s) ne
  have u (x : Fin n) (hx : t ≠ x) (d : Bit) :
      p (force M t d) [(x,1)] = p M [(x,1)] :=
    unchanged M k (sameForce M t d) (by simp; exact fun p => hx p.sink)
  rwa [u _ h.tb,u _ h.ty'] at e

theorem covAdj (tb : t ≠ b) (g : Adj G t b y) (M : Tab G)
    (hm : Pos M) (i : Bit) :
    p M [(y,1),(t,i)] - p M [(y,1)]*p M [(t,i)] =
    (q M y [(t,i),(b,1)]-q M y [(t,i),(b,0)]) *
      (p M [(b,1),(t,i)] - p M [(b,1)]*p M [(t,i)]) := by
  have e := g M hm i
  unfold predict avg at e
  have k := total M y b (L:=[(t,i)]) (p2 M hm tb.symm 0 i).ne' (p2 M hm tb.symm 1 i).ne'
  rw [qswap M (x:=b) (i:=0),qswap M (x:=b) (i:=1)] at k
  have l : p M [(b,0),(t,i)] = p M [(t,i)]-p M [(b,1),(t,i)] := by
    linarith [part M b [(t,i)]]
  rw [l] at k
  rw [← e,← k]
  ring

-- In the graph where T is a sink, the two adjustment equations give
-- the same covariance identity. Either T and B are independent or the
-- two conditional slopes coincide, forcing independence given B = 1.
theorem adjDichotomy (ac : Acyclic G) (tb : t ≠ b) (g : Adj G t b y) :
    (Indep G b t [] ∧ Indep G y t []) ∨ Indep G y t [(b,1)] := by
  have c (M : Tab G) (hm : Pos M) :
      detP M y t [] = (q M y [(t,1),(b,1)]-q M y [(t,1),(b,0)]) * detP M b t [] := by
    simp only [detP,pnil M ac hm,mul_one]
    exact covAdj tb g M hm 1
  suffices r : Indep G b t [] ∨ Indep G y t [(b,1)] by
    exact r.imp (fun e => ⟨e,fun M hm => by rw [c M hm,e M hm,mul_zero]⟩) id
  apply separate (rd b t []) (rd y t [(b,1)])
  intro M hm
  have ex (x : Fin n) :
      p M [(x,1),(t,0)] - p M [(x,1)]*p M [(t,0)] = -detP M x t [] := by
    have e : p M [(t,0)] = 1-p M [(t,1)] := by linarith [part M t [],pnil M ac hm]
    have f := part M t [(x,1)]
    rw [pswap M (x:=t) (i:=0),pswap M (x:=t) (i:=1)] at f
    unfold detP
    rw [pnil M ac hm,e]
    linarith
  have k := covAdj tb g M hm 0
  rw [ex,ex,c M hm] at k
  have e : detP M b t [] *
      ((q M y [(t,1),(b,1)] - q M y [(t,1),(b,0)]) -
       (q M y [(t,0),(b,1)] - q M y [(t,0),(b,0)])) = 0 := by linarith
  refine (mul_eq_zero.mp e).imp id (fun l => ?_)
  rw [detQ M y t [(b,1)] (p2 M hm tb 0 1).ne' (p2 M hm tb 1 1).ne']
  have a := g M hm 0
  have b' := g M hm 1
  unfold predict avg at a b'
  have u := congrArg (fun r => r * (1 - p M [(b,1)])) l
  change _ * (1 - p M [(b,1)]) = 0 * (1 - p M [(b,1)]) at u
  linarith

def slope (M : Tab G) (x a b : Fin n) (d : Bit) :=
  q M b [(x,1),(a,d)] - q M b [(x,0),(a,d)]

theorem slopeReg (xa : x ≠ a) (b : Fin n) (d : Bit) :
    Reg (G:=G) Pos (fun M => slope M x a b d) :=
  (rq b [(x,1),(a,d)] (fun M hm => p2 M hm xa 1 d)).sub
    (rq b [(x,0),(a,d)] (fun M hm => p2 M hm xa 0 d))

-- The error is the covariance of the inputs times the difference
-- between the two conditional slopes of B.
theorem weightDiff (ac : Acyclic G) (xa : x ≠ a) (b : Fin n) (M : Tab G) (hm : Pos M) :
    p M [(b,1)] - W M x a b =
    detP M x a [] * (slope M x a b 1 - slope M x a b 0) := by
  have t0 : p M [(x,0)] = 1-p M [(x,1)] := by linarith [part M x [],pnil M ac hm]
  have a0 : p M [(a,0)] = 1-p M [(a,1)] := by linarith [part M a [],pnil M ac hm]
  have r (i : Bit) : p M [(x,0),(a,i)] = p M [(a,i)]-p M [(x,1),(a,i)] := by
    linarith [part M x [(a,i)]]
  have c : p M [(x,1),(a,0)] = p M [(x,1)]-p M [(x,1),(a,1)] := by
    have l := part M a [(x,1)]
    rw [pswap M (x:=a) (i:=0),pswap M (x:=a) (i:=1)] at l
    linarith
  have d (i : Bit) := total M b x (L:=[(a,i)]) (p2 M hm xa 0 i).ne' (p2 M hm xa 1 i).ne'
  have k := part M a [(b,1)]
  rw [pswap M (x:=a) (i:=0),pswap M (x:=a) (i:=1),← d 0,← d 1] at k
  rw [← k]
  simp only [W,Fin.sum_univ_two,detP,slope,pnil M ac hm,t0,a0,r,c]
  ring

theorem swapW (M : Tab G) (t a b : Fin n) : W M t a b = W M a t b := by
  unfold W
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [qswap M (x:=t)]; ring

theorem slopeEq (xa : x ≠ a) (b : Fin n) (M : Tab G) (hm : Pos M) (d : Bit) :
    slope M x a b d * p M [(x,0),(a,d)] =
    q M b [(x,1),(a,d)] * p M [(a,d)] - p M [(b,1),(a,d)] := by
  have h := total M b x (L:=[(a,d)]) (p2 M hm xa 0 d).ne' (p2 M hm xa 1 d).ne'
  unfold slope
  rw [← h,← part M x [(a,d)]]
  ring

theorem slopeAlg {s t u v U V : ℝ}
    (h : t * (u - 1/2 * U) = s * (u - U))
    (k : t * (v - 1/2 * V) = s * (v - V)) :
    V*u - U*v = 0 ∨ s = 0 := by
  rw [← mul_eq_zero]
  have e : (V*u-U*v)*s =
      2*((t * (v-1/2*V)-s*(v-V))*(u-1/2*U) -
        (t * (u-1/2*U)-s*(u-U))*(v-1/2*V)) := by ring
  rw [e,h,k]; ring

-- Of the two inputs to the weight, let x be one with no descendants among a,b.
-- If the slopes agree universally, halve the probability of x = 1.
-- The marginal of (a,b) and the conditionals at x = 1 stay fixed.
-- The two slope identities force either zero covariance or zero slope.
theorem weightSep (ac : Acyclic G) (xa : x ≠ a) (ba : b ≠ a)
    (na : ¬Path G x a) (nb : ¬Path G x b) (w : Weights G x a b) :
    ¬Meet G x a ∨ DSep G {x} {b} {a} := by
  have h : Indep G x a [] ∨
      (∀ M : Tab G, Pos M → slope M x a b 1 - slope M x a b 0 = 0) := by
    apply separate (rd x a []) ((slopeReg xa b 1).sub (slopeReg xa b 0))
    intro M hm
    exact mul_eq_zero.mp ((weightDiff ac xa b M hm).symm.trans (by rw [w M hm,sub_self]))
  rcases h with h|h
  · exact .inl (noMeet ac h)
  have k : Indep G x a [] ∨ Indep G b x [(a,1)] := by
    apply separate (rd x a []) (rd b x [(a,1)])
    intro M hm
    let N := mix M (force M x 0) (1/2) (by constructor <;> norm_num)
    have hn : Pos N := mixP M hm (by norm_num)
    have e : Same M N x := sameMix M (sameForce M x 0) _ _
    have qn (d : Bit) : q N b [(x,1),(a,d)] = q M b [(x,1),(a,d)] :=
      scaledQ M (by decide) _ _ (by norm_num) _ _ _
    have pn (d : Bit) : p N [(a,d)] = p M [(a,d)] := unchanged M ac e (by simp [na])
    have bn (d : Bit) : p N [(b,1),(a,d)] = p M [(b,1),(a,d)] :=
      unchanged M ac e (by simp [na,nb])
    have u (d : Bit) : p N [(x,1),(a,d)] = 1/2 * p M [(x,1),(a,d)] := by
      unfold N
      rw [mixMass M (sameForce M x 0),forceMiss M x (show (0:Bit) ≠ 1 by decide)]; ring
    have l (d : Bit) :
        slope N x a b 1 * (p M [(a,d)]-1/2*p M [(x,1),(a,d)]) =
        slope M x a b 1 * (p M [(a,d)]-p M [(x,1),(a,d)]) := by
      have f (B : Tab G) (hb : Pos B) : slope B x a b 1 = slope B x a b d := by
        rcases (by decide : ∀ d : Bit, d = 0 ∨ d = 1) d with rfl|rfl
        · exact sub_eq_zero.mp (h B hb)
        · rfl
      have pm := part M x [(a,d)]
      have py := part N x [(a,d)]
      rw [u,pn] at py
      rw [f M hm,f N hn,← eq_sub_of_add_eq pm,← eq_sub_of_add_eq py,
        slopeEq xa b M hm,slopeEq xa b N hn,qn,pn,bn]
    have z := slopeAlg (l 0) (l 1)
    refine z.imp (fun hz => ?_) (fun hs => ?_)
    · unfold detP
      rw [pnil M ac hm]
      have c := part M a [(x,1)]
      rw [pswap M (x:=a) (i:=0),pswap M (x:=a) (i:=1)] at c
      have c' : p M [(a,0)] = 1-p M [(a,1)] := by linarith [part M a [],pnil M ac hm]
      rw [c',eq_sub_of_add_eq c] at hz
      linarith
    · rw [detQ M b x [(a,1)] (p2 M hm xa 0 1).ne' (p2 M hm xa 1 1).ne']
      exact sub_eq_zero.mp hs
  exact k.imp (noMeet ac) (fun i => (ciSep ac ba xa i).symm)

theorem weightCases (ac : Acyclic G) (h : Diff t a b y)
    (nt : ¬Path G t b) (w : Weights G t a b) :
    DSep G {a} {t} ∅ ∨ DSep G {a} {b} {t} ∨ DSep G {t} {b} {a} := by
  by_cases p : Path G t a
  · have na : ¬Path G a b := fun e => nt (p.trans e)
    have na' : ¬Path G a t := by
      obtain ⟨r,hr⟩ := ac
      intro e
      exact ((p.rank hr).resolve_left h.ta).not_ge ((e.rank hr).resolve_left h.ta.symm).le
    have w' : Weights G a t b := fun M hm => (swapW M a t b).trans (w M hm)
    exact (weightSep ac h.ta.symm h.tb.symm na' na w').imp sep0 Or.inl
  · exact (weightSep ac h.ta h.ab.symm p nt w).imp (fun e => (sep0 e).symm) Or.inr

theorem backCuts (ac : Acyclic G) (h : Diff t a b y) (g : Good G t a b y) :
    DSep (under G {t}) {t} {y} {b} ∧ ¬Meet (under (under G {t}) {b}) t y := by
  have ac' := subAc ac (usub G t)
  rcases adjDichotomy ac' h.tb (adjSink ac h g) with ⟨bt,yt⟩|ind
  · have k : ¬Meet (under (under G {t}) {b}) t y :=
      fun m => noMeet ac' yt (m.flip.sub (usub _ _))
    exact ⟨sep1 k (fun m => noMeet ac' bt (m.flip.sub (usub _ _))),k⟩
  · exact ⟨(ciSep ac' h.by'.symm h.tb ind).symm,
      fun m => noAvoid ac' h.by'.symm h.tb ind m.flip⟩

theorem firstCase (m : ¬Meet (under G {t}) b y)
    (k : ¬Meet (under (under G {t}) {b}) t y) :
    DSep (under G {t}) {t} {y} ∅ ∧ DSep G {b} {y} {t} := by
  have e : ¬Meet (under G {t}) t y := by
    rintro ⟨i,p,q⟩
    have ib : ¬Path (under G {t}) i b := fun r => m ⟨i,r,q⟩
    have no : ¬Path (under (under G {t}) {b}) i b := fun r => ib (r.sub (usub _ _))
    exact k ⟨i,(p.split b).resolve_right no,(q.split b).resolve_right no⟩
  exact ⟨sep0 e,(sep1 (fun r => m r.flip) (fun r => e r.flip)).symm⟩

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr hv
  have h : Diff (r 0) (r 2) (r 3) (r 1) :=
    ⟨hr.ne (by decide),hr.ne (by decide),hr.ne (by decide),
     hr.ne (by decide),hr.ne (by decide),hr.ne (by decide)⟩
  have good := goodOf ac h hv
  obtain ⟨cut,avoid⟩ := backCuts ac h good
  simp only [C,Crit.Holds,Mut.graph,roleSet_nil,roleSet_cons,insert_empty_eq,bar_empty,under_empty]
  by_cases m : Meet (under G {r 0}) (r 3) (r 1)
  · obtain ⟨nt,w⟩ := secondData ac h good m
    refine Or.inr ⟨?_,cut,weightCases ac h nt w⟩
    intro ha
    obtain ⟨j,hj,p⟩ := ancPath ha
    obtain rfl := mem_singleton.mp hj
    exact nt p
  · exact Or.inl (firstCase m avoid)
end

end IdTheory.Discovered.Shape37

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape37.F IdTheory.Discovered.Shape37.C :=
  IdTheory.Discovered.Shape37.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape37.F IdTheory.Discovered.Shape37.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape37.necessary

#print axioms IdTheory.Discovered.Shape37.necessary
