import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape38

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))) ∨ (({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], []⟩ [3] [0] []))) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

-- We test validity on one binary model per subgraph. Positive edge
-- coefficients let us detect treks by second moments. The same test
-- works in the graph with outgoing treatment edges removed, using
-- residuals. This gives both branches of the criterion without any
-- assumption about do-calculus.
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

variable {n : ℕ}
abbrev N (n : ℕ) := Fin n
variable {G H : Graph (N n)} {i j k t y b a : N n}

inductive Path (G : Graph (N n)) (i : N n) : N n → Prop
  | here : Path G i i
  | step {j k : N n} : Path G i j → j ∈ G k → Path G i k

def Trek (G : Graph (N n)) (i j : N n) := ∃ u, Path G u i ∧ Path G u j

theorem Path.trans (h : Path G i j) (g : Path G j k) : Path G i k := by
  induction g with
  | here => exact h
  | step _ e ih => exact ih.step e

theorem Path.sub (h : Path G i j) (s : G.Sub H) : Path H i j := by
  induction h with
  | here => exact .here
  | step _ e ih => exact ih.step (s _ e)

def Ranked (G : Graph (N n)) (r : N n → ℕ) := ∀ i j, j ∈ G i → r j < r i
variable {r : N n → ℕ}

theorem Ranked.sub (g : Ranked H r) (s : G.Sub H) : Ranked G r :=
  fun i j e => g i j (s i e)

theorem Path.le (h : Path G i j) (hr : Ranked G r) : r i ≤ r j := by
  induction h with
  | here => exact le_rfl
  | step _ e ih => exact le_trans ih (hr _ _ e).le

theorem Path.last (h : Path G i j) (ne : i ≠ j) : ∃ p ∈ G j, Path G i p := by
  cases h with
  | here => exact (ne rfl).elim
  | step h e => exact ⟨_, e, h⟩

theorem Path.lt (h : Path G i j) (hr : Ranked G r) (ne : i ≠ j) : r i < r j := by
  obtain ⟨p,e,g⟩ := h.last ne
  exact lt_of_le_of_lt (g.le hr) (hr _ _ e)

theorem cutSub (G : Graph (N n)) (b : N n) : (under G {b}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem inSub (G : Graph (N n)) (b : N n) : (bar G {b}).Sub G := by
  intro i
  simp [bar]
  split <;> simp

theorem Path.cut (h : Path G i j) (avoid : ¬ Path G b j ∨ r j ≤ r b ∧ Ranked G r) :
    Path (under G {b}) i j := by
  induction h with
  | here => exact .here
  | @step p q h e ih =>
    have hn : p ≠ b := by
      rintro rfl
      rcases avoid with f | ⟨le,hr⟩
      · exact f (.step .here e)
      · exact (hr _ _ e).not_ge le
    apply Path.step _ (mem_sdiff.mpr ⟨e, by simpa using hn⟩)
    apply ih
    rcases avoid with f | ⟨le,hr⟩
    · exact Or.inl fun g => f (g.step e)
    · exact Or.inr ⟨le_trans (hr _ _ e).le le,hr⟩

theorem Path.keep (h : Path G i j) (avoid : ∀ u, Path G i u → Path G u j → u = b → i = b)
    (hr : Ranked G r) : Path (bar G {b}) i j := by
  induction h with
  | here => exact .here
  | @step p q h e ih =>
    have hn : q ≠ b := by
      intro eq
      have hi := avoid _ (h.step e) .here eq
      have := h.le hr
      rw [hi, ← eq] at this
      exact (hr _ _ e).not_ge this
    exact .step (ih (fun u g d => avoid u g (d.step e))) (by simp [bar, hn, e])

theorem Trek.flip (h : Trek G i j) : Trek G j i := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨u,q,p⟩

theorem Trek.extend (h : Trek G i j) (e : i ∈ G k) : Trek G k j := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨u,p.step e,q⟩

theorem anc_path {s : Finset (N n)} (h : i ∈ ancestors G s) : ∃ v ∈ s, Path G i v := by
  unfold ancestors at h
  generalize Fintype.card (N n) = m at h
  induction m generalizing i with
  | zero => exact ⟨i,h,.here⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at h
    simp only [addParents,mem_union,mem_filter] at h
    rcases h with h|h
    · exact ih h
    obtain ⟨p,hp,e⟩ := h.2
    obtain ⟨v,hv,g⟩ := ih hp
    exact ⟨v,hv,(Path.step .here e).trans g⟩

-- Color the ancestors by two disjoint classes closed under taking
-- parents outside Z. Even a moral edge joining two parents preserves
-- the color, since both parents inherit the color of the child.
theorem colorSep {Z : Finset (N n)} (L R : N n → Prop)
    (li : L i) (rj : R j) (z : ∀ k ∈ Z, L k ∨ R k)
    (dis : ∀ k, L k → R k → False)
    (cl : ∀ u v, u ∈ G v → u ∉ Z → L v → L u)
    (cr : ∀ u v, u ∈ G v → u ∉ Z → R v → R u) :
    DSepDir G {i} {j} Z := by
  let A := ancestors G ({i} ∪ {j} ∪ Z)
  have cov : ∀ k ∈ A, L k ∨ R k := by
    intro k hk
    obtain ⟨w,hw,p⟩ := anc_path hk
    have hw' : L w ∨ R w := by
      simp only [mem_union, mem_singleton] at hw
      rcases hw with (rfl|rfl)|h
      · exact Or.inl li
      · exact Or.inr rj
      · exact z _ h
    clear hw hk
    induction p with
    | here => exact hw'
    | @step u v p e ih =>
      apply ih
      by_cases h : u ∈ Z
      · exact z u h
      exact hw'.imp (cl u v e h) (cr u v e h)
  have inv : ∀ m k, k ∈ (addNeighbours G A Z)^[m] ({i} \ Z) → k ∉ Z ∧ L k := by
    intro m
    induction m with
    | zero =>
      intro k hk
      obtain ⟨h,g⟩ := mem_sdiff.mp hk
      rw [mem_singleton.mp h] at *
      exact ⟨g,li⟩
    | succ m ih =>
      intro v hv
      rw [Function.iterate_succ_apply'] at hv
      simp only [addNeighbours, mem_union, mem_filter] at hv
      rcases hv with h|⟨_,nv,u,hu,au,av,e⟩
      · exact ih v h
      obtain ⟨nu,lu⟩ := ih u hu
      refine ⟨nv,?_⟩
      rcases e with e|e|⟨w,hw,eu,ev⟩
      · exact cl v u e nv lu
      · exact (cov v av).resolve_right fun rv => dis u lu (cr u v e nu rv)
      · exact cl v w ev nv ((cov w hw).resolve_right fun rw => dis u lu (cr u w eu nu rw))
  apply disjoint_left.mpr
  intro k hk h
  have g := (inv _ _ hk).2
  rw [mem_singleton.mp (mem_sdiff.mp h).1] at g
  exact dis j g rj

theorem sepColors {Z : Finset (N n)} (L R : N n → Prop)
    (li : L i) (rj : R j) (z : ∀ k ∈ Z, L k ∨ R k)
    (dis : ∀ k, L k → R k → False)
    (cl : ∀ u v, u ∈ G v → u ∉ Z → L v → L u)
    (cr : ∀ u v, u ∈ G v → u ∉ Z → R v → R u) :
    DSep G {i} {j} Z :=
  ⟨colorSep L R li rj z dis cl cr,
   colorSep R L rj li (fun k h => (z k h).symm) (fun k q p => dis k p q) cr cl⟩

theorem sep0 (h : ¬ Trek G i j) : DSep G {i} {j} ∅ :=
  sepColors (fun u => Path G u i) (fun u => Path G u j) .here .here (by simp)
    (fun u p q => h ⟨u,p,q⟩) (fun _ _ e _ p => (Path.step .here e).trans p)
    (fun _ _ e _ p => (Path.step .here e).trans p)

theorem sep1aux (h : ¬ Trek (under G {b}) i j) (g : ¬ Trek (under G {b}) i b) :
    DSep G {i} {j} {b} := by
  let P := fun u v => Path (under G {b}) u v
  have ext : ∀ u v w, u ∈ G v → u ∉ ({b} : Finset _) → P v w → P u w :=
    fun _ _ _ e n p => (Path.step .here (mem_sdiff.mpr ⟨e,n⟩)).trans p
  apply sepColors (fun u => P u i) (fun u => P u j ∨ P u b) .here (.inl .here)
  · intro k hk
    rw [mem_singleton.mp hk]
    exact .inr (.inr .here)
  · rintro u p (q|q)
    · exact h ⟨u,p,q⟩
    · exact g ⟨u,p,q⟩
  · exact fun u v => ext u v i
  · exact fun u v e n q => q.imp (ext u v j e n) (ext u v b e n)

theorem sep1 (h : ¬ Trek (under G {b}) i j)
    (g : ¬ (Trek (under G {b}) i b ∧ Trek (under G {b}) j b)) :
    DSep G {i} {j} {b} := by
  by_cases p : Trek (under G {b}) i b
  · exact (sep1aux (fun q => h q.flip) (fun q => g ⟨p,q⟩)).symm
  · exact sep1aux h p

-- A symmetric covariance array with the linear recursion at the later vertex.
structure CovRec (G : Graph (N n)) (r : N n → ℕ) (c : ℝ)
    (d : N n → N n → ℝ) : Prop where
  rank : Ranked G r
  pos : 0 < c
  sym : ∀ i j, d i j = d j i
  diag : ∀ i, 0 < d i i
  recEq : ∀ i j, i ≠ j → r j ≤ r i → d i j = ∑ p ∈ G i, c * d p j

theorem pairInd (hr : Ranked G r) (P : N n → N n → Prop)
    (sym : ∀ i j, P i j → P j i) (diag : ∀ i, P i i)
    (step : ∀ i j, i ≠ j → r j ≤ r i → (∀ p ∈ G i, P p j) → P i j) :
    ∀ i j, P i j := by
  suffices ∀ m i j, r i + r j < m → P i j from fun i j => this _ i j (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i j h; omega
  | succ m ih =>
    intro i j h
    by_cases eq : i = j
    · subst j; exact diag i
    rcases le_total (r j) (r i) with le|le
    · exact step i j eq le fun p e => ih p j (by have := hr _ _ e; omega)
    · exact sym j i (step j i (Ne.symm eq) le fun p e => ih p i (by have := hr _ _ e; omega))

variable {c : ℝ} {d : N n → N n → ℝ}

theorem CovRec.support (D : CovRec G r c d) :
    ∀ i j, 0 ≤ d i j ∧ (0 < d i j ↔ Trek G i j) := by
  apply pairInd D.rank
  · intro i j h
    rw [D.sym j i]
    exact ⟨h.1,h.2.trans ⟨Trek.flip,Trek.flip⟩⟩
  · intro i
    exact ⟨(D.diag i).le,fun _ => ⟨i,.here,.here⟩,fun _ => D.diag i⟩
  · intro i j ne le ih
    rw [D.recEq i j ne le]
    have nn : ∀ p ∈ G i, 0 ≤ c * d p j :=
      fun p e => mul_nonneg D.pos.le (ih p e).1
    refine ⟨sum_nonneg nn,?_,?_⟩
    · intro h
      by_contra hn
      apply h.ne'
      exact sum_eq_zero fun p e => mul_eq_zero_of_right _
        (le_antisymm (not_lt.mp fun hp => hn (((ih p e).2.mp hp).extend e)) (ih p e).1)
    · rintro ⟨u,p,q⟩
      have un : u ≠ i := by
        rintro rfl
        exact (q.lt D.rank ne).not_ge le
      obtain ⟨k,e,f⟩ := p.last un
      exact sum_pos' nn ⟨k,e,mul_pos D.pos ((ih k e).2.mpr ⟨u,f,q⟩)⟩

theorem CovRec.zero (D : CovRec G r c d) (h : ¬ Trek G i j) : d i j = 0 :=
  le_antisymm (not_lt.mp fun p => h ((D.support i j).2.mp p)) (D.support i j).1

theorem CovRec.nz (D : CovRec G r c d) (h : Trek G i j) : d i j ≠ 0 :=
  ((D.support i j).2.mpr h).ne'

-- These are the two trek exclusions used in sep1. Before reaching
-- the rank of b the relevant products vanish. Later, both sides
-- satisfy the same recursion, with d b b = 1 at the boundary.
theorem CovRec.factor (D : CovRec G r c d) (db : d b b = 1) :
    ∀ i j, i ≠ b → j ≠ b → ¬ Trek (under G {b}) i j →
      ¬ (Trek (under G {b}) i b ∧ Trek (under G {b}) j b) →
      d i j = d i b * d j b := by
  apply pairInd D.rank
  · intro i j ih ni nj h g
    rw [D.sym, mul_comm]
    exact ih nj ni (fun t => h t.flip) fun t => g t.symm
  · intro i _ _ h
    exact (h ⟨i,.here,.here⟩).elim
  · intro i j ne le ih ni nj h g
    by_cases hi : r i ≤ r b
    · have pull : ∀ u v, r u ≤ r b → r v ≤ r b → Trek G u v → Trek (under G {b}) u v := by
        rintro u v hu hv ⟨w,p,q⟩
        exact ⟨w,p.cut (.inr ⟨hu,D.rank⟩),q.cut (.inr ⟨hv,D.rank⟩)⟩
      have hj := le_trans le hi
      rw [D.zero (fun t => h (pull i j hi hj t))]
      by_cases t : Trek G i b
      · rw [D.zero (i := j) (j := b) (fun s => g ⟨pull _ _ hi le_rfl t,pull _ _ hj le_rfl s⟩),mul_zero]
      · rw [D.zero t,zero_mul]
    rw [D.recEq i j ne le, D.recEq i b ni (le_of_not_ge hi), sum_mul]
    apply sum_congr rfl
    intro p e
    by_cases f : p = b
    · subst p
      rw [db,D.sym b j]
      ring
    have pe : p ∈ under G {b} i := mem_sdiff.mpr ⟨e,by simpa using f⟩
    rw [ih p e f nj (fun s => h (s.extend pe)) (fun s => g ⟨s.1.extend pe,s.2⟩),mul_assoc]

-- Encode the two values by +1 and -1. Each conditional mean is
-- the sum of the parent spins divided by n+1, strictly between
-- -1 and 1 even at the largest possible parent count.
abbrev Bit := Fin 2
abbrev State (n : ℕ) := N n → Bit
abbrev BM (G : Graph (N n)) := Model G (fun _ => Bit)
def plus (n : ℕ) : State n := fun _ => 0
def spin (v : Bit) : ℝ := if v = 0 then 1 else -1
def X (i : N n) (w : State n) := spin (w i)
def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
def avg (G : Graph (N n)) (i : N n) (w : State n) := ∑ j ∈ G i, rate n * X j w

theorem rate_pos (n : ℕ) : 0 < rate n := by
  unfold rate
  exact div_pos one_pos (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)

theorem spin_sq (v : Bit) : spin v * spin v = 1 := by
  unfold spin
  split <;> norm_num

theorem avg_local (w z : State n) (e : ∀ j ∈ G i, w j = z j) : avg G i w = avg G i z :=
  sum_congr rfl fun j h => by simp only [X,e j h]

def binary (G : Graph (N n)) : BM G where
  cpt i w v := (1 + spin v * avg G i w) / 2
  local_ i w z e := by rw [avg_local w z e]
  pos i w v := by
    have bound : |avg G i w| < 1 := by
      unfold avg
      apply lt_of_le_of_lt (abs_sum_le_sum_abs _ _)
      have eq : ∀ j, |rate n * X j w| = rate n := by
        intro j
        rw [abs_mul,abs_of_pos (rate_pos n)]
        unfold X spin
        split <;> simp
      simp only [eq, sum_const, nsmul_eq_mul]
      simp only [rate, ← mul_div_assoc,mul_one]
      rw [div_lt_iff₀ (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)]
      have hh : ((G i).card : ℝ) ≤ n := by
        exact_mod_cast (show (G i).card ≤ n by simpa [N] using card_le_univ (G i))
      linarith
    obtain ⟨h1,h2⟩ := abs_lt.mp bound
    unfold spin
    split <;> linarith
  norm i w := by
    rw [Fin.sum_univ_two]
    norm_num [spin]
    ring

-- Eliminate vertices in reverse rank order down to i.
theorem centered (M : BM G) (hr : Ranked G r) (i : N n) (f : State n → ℝ)
    (loc : ∀ (w : State n) (m : N n) (v : Bit), m ≠ i → r i < r m →
      f (Function.update w m v) = f w)
    (zero : ∀ w, ∑ v, M.cpt i w v * f (Function.update w i v) = 0)
    (U : Finset (N n)) (hi : i ∈ U) (x : State n) :
    ∑ w ∈ off U x, (∏ j ∈ U, M.cpt j w (w j)) * f w = 0 := by
  induction U using Finset.strongInduction with
  | H U ih =>
    have sel : ∃ m ∈ U, (∀ j ∈ U, r j ≤ r m) ∧ (m ≠ i → r i < r m) := by
      obtain ⟨m,hm,mx⟩ := U.exists_max_image r ⟨i,hi⟩
      by_cases h : r i < r m
      · exact ⟨m,hm,mx,fun _ => h⟩
      · exact ⟨i,hi,fun j hj => le_trans (mx j hj) (not_lt.mp h),fun f => (f rfl).elim⟩
    obtain ⟨m,hm,hmax,gt⟩ := sel
    have hn := notMem_erase m U
    have key : ∀ (w : State n) (v : Bit),
        (∏ j ∈ insert m (U.erase m), M.cpt j (Function.update w m v) (Function.update w m v j)) =
          M.cpt m w v * ∏ j ∈ U.erase m, M.cpt j w (w j) := by
      intro w v
      have cl : ∀ j ∈ U, M.cpt j (Function.update w m v) = M.cpt j w := by
        intro j hj
        apply M.local_
        intro k hk
        apply Function.update_of_ne
        rintro rfl
        exact (hr _ _ hk).not_ge (hmax j hj)
      rw [prod_insert hn,Function.update_self,cl m hm]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [cl j (mem_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    rw [← insert_erase hm, sum_off_insert hn]
    simp only [key]
    by_cases eq : m = i
    · subst m
      apply sum_eq_zero
      intro w _
      simp_rw [mul_right_comm (M.cpt i w _), ← sum_mul,zero,zero_mul]
    · have red := ih _ (erase_ssubset hm) (mem_erase.mpr ⟨Ne.symm eq,hi⟩)
      simp_rw [fun w v => loc w m v eq (gt eq), ← sum_mul, M.norm, one_mul]
      exact red

theorem mean_eq (hr : Ranked G r) (S : Finset (N n)) (hi : i ∉ S)
    (g : State n → ℝ)
    (loc : ∀ (w : State n) (m : N n) (v : Bit), m = i ∨ r i < r m →
      g (Function.update w m v) = g w)
    (x : State n) :
    (∑ w, (binary G).doJoint S x w * (X i w * g w)) =
      ∑ p ∈ G i, rate n * ∑ w, (binary G).doJoint S x w * (X p w * g w) := by
  have au : ∀ w m v, r i ≤ r m → avg G i (Function.update w m v) = avg G i w := by
    intro w m v h
    exact avg_local _ _ fun j e => Function.update_of_ne (by rintro rfl; exact (hr _ _ e).not_ge h) _ _
  let f := fun w => (X i w - avg G i w) * g w
  have k := centered (binary G) hr i f (by
    intro w m v ne le
    simp only [f, X, Function.update_of_ne (Ne.symm ne),au w m v le.le,loc w m v (.inr le)]) (by
    intro w
    rw [Fin.sum_univ_two]
    simp only [f,binary,X,Function.update_self,au w i _ le_rfl,loc w i _ (.inl rfl)]
    norm_num [spin]
    ring) (univ \ S) (by simp [hi]) x
  have z : ∑ w, (binary G).doJoint S x w * f w = 0 := by
    rw [← k]
    unfold off Model.doJoint
    simp only [sum_filter,mem_sdiff,mem_univ,true_and,not_not,ite_mul,zero_mul]
  rw [← sub_eq_zero, ← z]
  simp only [mul_sum]
  rw [sum_comm (s := G i)]
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro w _
  simp only [f,avg,sub_mul,mul_sub,sum_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro p _
  ring

def obs (G : Graph (N n)) := (binary G).joint
def post (G : Graph (N n)) (t : N n) := (binary G).doJoint {t} (plus n)
def rho (G : Graph (N n)) (i j : N n) := ∑ w, obs G w * (X i w * X j w)
def eta (G : Graph (N n)) (t i : N n) := ∑ w, post G t w * X i w

theorem obs_one (hr : Ranked G r) : ∑ w, obs G w = 1 := by
  have h := (binary G).sum_doJoint ⟨r,hr⟩ ∅ (plus n)
  rw [Model.doJoint_empty] at h
  exact h

theorem obs_pos (G : Graph (N n)) (w : State n) : 0 < obs G w :=
  by unfold obs Model.joint; exact prod_pos fun i _ => (binary G).pos i w (w i)

theorem post_one (hr : Ranked G r) (t : N n) : ∑ w, post G t w = 1 :=
  (binary G).sum_doJoint ⟨r,hr⟩ {t} (plus n)

theorem eta_self (hr : Ranked G r) (t : N n) : eta G t t = 1 := by
  unfold eta
  rw [← post_one hr t]
  apply sum_congr rfl
  intro w _
  by_cases e : w t = 0
  · simp [X,e,spin]
  · simp [post,Model.doJoint,plus,e]

theorem eta_rec (hr : Ranked G r) (hi : i ≠ t) :
    eta G t i = ∑ p ∈ G i, rate n * eta G t p := by
  simpa only [eta,post,mul_one] using
    mean_eq hr {t} (i := i) (by simp [hi]) (fun _ => 1) (by intros; rfl) (plus n)

theorem eta_zero (hr : Ranked G r) (h : ¬ Path G t i) : eta G t i = 0 := by
  suffices ∀ m j, r j < m → ¬ Path G t j → eta G t j = 0 from
    this _ _ (Nat.lt_succ_self _) h
  intro m
  induction m with
  | zero => intro j lt; omega
  | succ m ih =>
    intro j lt hn
    rw [eta_rec hr (show j ≠ t by rintro rfl; exact hn .here)]
    apply sum_eq_zero
    intro p e
    rw [ih p (by have := hr _ _ e; omega) (fun g => hn (g.step e)),mul_zero]

theorem rho_sym (G : Graph (N n)) (i j : N n) : rho G i j = rho G j i :=
  sum_congr rfl fun _ _ => by rw [mul_comm (X i _)]

theorem rho_self (hr : Ranked G r) (i : N n) : rho G i i = 1 := by
  simp only [rho,X,spin_sq,mul_one,obs_one hr]

theorem rho_rec (hr : Ranked G r) : CovRec G r (rate n) (rho G) := by
  refine ⟨hr,rate_pos n,rho_sym G,fun i => by rw [rho_self hr]; exact one_pos,?_⟩
  intro i j ne le
  have h := mean_eq hr ∅ (i := i) (by simp) (X j) (by
    intro w m v lt
    have : j ≠ m := by
      rintro rfl
      exact lt.elim (fun h => ne h.symm) fun h => h.not_ge le
    exact congrArg spin (Function.update_of_ne this _ _)) (plus n)
  rw [Model.doJoint_empty] at h
  exact h

theorem rho_lt (hr : Ranked G r) (ne : i ≠ j) : rho G i j < 1 := by
  unfold rho
  rw [← obs_one hr]
  apply sum_lt_sum
  · intro w _
    apply mul_le_of_le_one_right (obs_pos G w).le
    unfold X spin
    split_ifs <;> norm_num
  · let w := Function.update (plus n) j (1 : Bit)
    refine ⟨w,mem_univ _,?_⟩
    have h : X i w = 1 := by simp [X,w,ne,plus,spin]
    have g : X j w = -1 := by norm_num [X,w,spin]
    rw [h,g]
    linarith [obs_pos G w]

theorem rho_sq (hr : Ranked G r) (ne : i ≠ j) : 0 < 1 - (rho G i j)^2 := by
  have hn := ((rho_rec hr).support i j).1
  have lt := rho_lt hr ne
  nlinarith

-- Keep X_t itself and replace every other X_i by X_i - eta_i X_t,
-- where eta_i is its mean under intervention at spin +1. The array
-- res of second moments then obeys CovRec on the cut graph.
def gain (G : Graph (N n)) (t i : N n) : ℝ := if i = t then 0 else eta G t i
def res (G : Graph (N n)) (t i j : N n) :=
  rho G i j - gain G t i * (rho G t j - gain G t j) - gain G t j * rho G i t

theorem gain_early (hr : Ranked G r) (le : r i ≤ r t) : gain G t i = 0 := by
  unfold gain
  split
  · rfl
  · rename_i ne
    exact eta_zero hr fun g => (g.lt hr (Ne.symm ne)).not_ge le

theorem res_t (hr : Ranked G r) (t j : N n) : res G t t j = rho G t j - gain G t j := by
  simp [res,gain,rho_self hr]

theorem res_rec (hr : Ranked G r) (t : N n) :
    CovRec (under G {t}) r (rate n) (res G t) := by
  have R := rho_rec hr
  refine ⟨hr.sub (cutSub G t),rate_pos n,?_,?_,?_⟩
  · intro i j
    unfold res
    rw [rho_sym G i j,rho_sym G i t,rho_sym G j t]
    ring
  · intro i
    by_cases e : i = t
    · subst i
      simp [res_t hr,gain,rho_self hr]
    unfold res
    rw [rho_self hr,rho_sym G i t]
    nlinarith [rho_sq hr (Ne.symm e), sq_nonneg (gain G t i - rho G t i)]
  intro i j ne le
  unfold under
  rw [sdiff_singleton_eq_erase]
  by_cases h : r i ≤ r t
  · have nt : t ∉ G i := fun e => (hr _ _ e).not_ge h
    rw [erase_eq_of_notMem nt]
    simp only [res, gain_early hr h,gain_early hr (le_trans le h),zero_mul,sub_zero]
    rw [R.recEq i j ne le]
    apply sum_congr rfl
    intro p e
    rw [gain_early hr (le_trans (hr _ _ e).le h),zero_mul,sub_zero]
  have ti : i ≠ t := by rintro rfl; exact h le_rfl
  have g : gain G t i = ∑ p ∈ G i, rate n * eta G t p := by
    rw [gain,ite_eq_right ti,eta_rec hr ti]
  rw [res,g,R.recEq i j ne le,R.recEq i t ti (le_of_not_ge h),sum_mul,mul_sum,
    ← sum_sub_distrib,← sum_sub_distrib]
  symm
  apply sum_subset_zero_on_sdiff (erase_subset t (G i))
  · intro p hp
    have e : p = t := by
      by_contra f
      exact (mem_sdiff.mp hp).2 (mem_erase.mpr ⟨f,(mem_sdiff.mp hp).1⟩)
    subst p
    rw [eta_self hr,rho_self hr]
    ring
  · intro p hp
    simp only [res,gain,ite_eq_right (ne_of_mem_erase hp)]
    ring


-- Sign symmetry leaves only even moments in margins on at most three bits.
def negBits (w : State n) : State n := fun i => if w i = 0 then 1 else 0

theorem bit_cases (v : Bit) : v = 0 ∨ v = 1 := by unfold Bit at *; omega

theorem neg_inv : Function.Involutive (negBits (n := n)) := by
  intro w
  funext i
  rcases bit_cases (w i) with h|h <;> simp [negBits,h]

theorem neg_X (w : State n) (i : N n) : X i (negBits w) = - X i w := by
  rcases bit_cases (w i) with h|h <;> norm_num [X,negBits,spin,h]

theorem neg_obs (G : Graph (N n)) (w : State n) : obs G (negBits w) = obs G w := by
  unfold obs Model.joint
  apply prod_congr rfl
  intro i _
  change (1 + X i (negBits w) * avg G i (negBits w))/2 = (1 + X i w * avg G i w)/2
  simp [avg,neg_X,mul_neg,sum_neg_distrib]

def hit (S : Finset (N n)) (x w : State n) : ℝ :=
  if ∀ i ∈ S, w i = x i then 1 else 0

theorem hit_ins (i : N n) (S : Finset (N n)) (x w : State n) :
    hit (insert i S) x w = ((1 + X i x * X i w)/2) * hit S x w := by
  have h : (1 + X i x * X i w)/2 = if w i = x i then (1:ℝ) else 0 := by
    rcases bit_cases (w i) with e|e <;> rcases bit_cases (x i) with g|g <;>
      norm_num [e,g,X,spin]
  rw [h]
  simp only [hit,mem_insert,forall_eq_or_imp]
  split_ifs <;> simp_all

theorem hit_one (i : N n) (x w : State n) :
    hit {i} x w = (1 + X i x * X i w)/2 := by
  rw [show ({i} : Finset _) = insert i ∅ from rfl, hit_ins]
  simp [hit]

theorem even_marg (G : Graph (N n)) (S : Finset (N n)) (x : State n) :
    marg (obs G) S x =
      ∑ w, obs G w * ((hit S x w + hit S x (negBits w))/2) := by
  let f := fun w => obs G w * hit S x w
  have h : marg (obs G) S x = ∑ w, f w := by
    simp [marg,sum_filter,f,hit]
  have g : ∑ w, obs G w * hit S x (negBits w) = ∑ w, f w := by
    simpa only [f,Function.Involutive.coe_toPerm,neg_obs] using
      Equiv.sum_comp (Function.Involutive.toPerm negBits neg_inv) f
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, g, h]
  unfold f
  ring

theorem margin1 (hr : Ranked G r) (i : N n) (x : State n) :
    marg (obs G) {i} x = 1 / 2 := by
  rw [even_marg,← obs_one hr, sum_div]
  apply sum_congr rfl
  intro w _
  rw [hit_one,hit_one,neg_X]
  ring

theorem margin2 (hr : Ranked G r) (i j : N n) (x : State n) :
    marg (obs G) {i,j} x = (1 + X i x * X j x * rho G i j)/4 := by
  rw [even_marg,← obs_one hr,rho,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro w _
  simp only [hit_ins,hit_one,neg_X]
  ring

theorem margin3 (hr : Ranked G r) (i j k : N n) (x : State n) :
    marg (obs G) {i,j,k} x = (1 + X i x * X j x * rho G i j +
      X i x * X k x * rho G i k + X j x * X k x * rho G j k)/8 := by
  rw [even_marg,← obs_one hr]
  simp only [rho,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro w _
  simp only [hit_ins,hit_one,neg_X]
  ring

theorem pairCond (hr : Ranked G r) (i j : N n) (x : State n) :
    cond (obs G) {i} {j} x = (1 + X i x * X j x * rho G i j)/2 := by
  rw [cond,← insert_eq,margin1 hr,margin2 hr]
  ring

theorem triCond (hr : Ranked G r) (y t b : N n) (x : State n) :
    cond (obs G) {y} {t,b} x = (1 + X y x * X t x * rho G t y +
      X y x * X b x * rho G b y + X t x * X b x * rho G t b) /
      (2*(1 + X t x * X b x * rho G t b)) := by
  rw [cond,← insert_eq,margin2 hr,margin3 hr,rho_sym G y t,rho_sym G y b]
  rw [div_div_div_comm,div_mul_eq_div_div]
  ring

theorem effect_val (hr : Ranked G r) (t y : N n) :
    (binary G).effect t y (plus n) = (1 + eta G t y)/2 := by
  change marg (post G t) {y} (plus n) = _
  rw [← post_one hr t,eta,← sum_add_distrib,sum_div,marg,sum_filter]
  apply sum_congr rfl
  intro w _
  rcases bit_cases (w y) with h|h <;> norm_num [plus,X,spin,h]

-- With T fixed at spin +1, the successive draws A, T′, B give B
-- mean rho(T,A)^2 rho(T,B). Average the two outcome probabilities
-- using this mean.
def blend (u v : ℝ) (D : Bit → ℝ) :=
  (1 + u^2 * v)/2 * D 0 + (1 - u^2 * v)/2 * D 1

theorem blend_calc (u v : ℝ) (D : Bit → ℝ) :
    (∑ w : Bit, ∑ s : Bit, (1 + spin s * u)/2 *
      (D w * ∑ z : Bit, (1 + spin w * spin z * v)/2 * ((1 + spin z * spin s * u)/2))) =
      blend u v D := by
  simp only [Fin.sum_univ_two,blend]
  norm_num [spin]
  ring

def outcome (v p q : ℝ) (w : Bit) :=
    (1 + p + spin w * q + spin w * v) / (2 * (1 + spin w * v))

theorem blend_id (u v p q e : ℝ) (lo : 0 ≤ v) (hi : v < 1)
    (h : blend u v (outcome v p q) = (1 + e)/2) :
    (p - e) * (1 - v^2) = v * (1 - u^2) * (q - v * p) := by
  let D := outcome v p q
  have h0 : D 0 * (2 * (1 + v)) = 1 + p + q + v := by
    simp only [D,outcome,show spin 0 = 1 from rfl,one_mul]
    exact div_mul_cancel₀ _ (by linarith)
  have h1 : D 1 * (2 * (1 - v)) = 1 + p - q - v := by
    simp only [D,outcome,show spin 1 = -1 from rfl,neg_one_mul,← sub_eq_add_neg]
    exact div_mul_cancel₀ _ (by linarith)
  change (1 + u^2 * v)/2 * D 0 + (1 - u^2 * v)/2 * D 1 = (1 + e)/2 at h
  have h' := congrArg (fun z => z * (2 * (1 - v^2))) h
  have e0 := congrArg (fun z => z * ((1 + u^2*v)*(1-v)/2)) h0
  have e1 := congrArg (fun z => z * ((1 - u^2*v)*(1+v)/2)) h1
  linarith only [h',e0,e1]

theorem sum_at (i : N n) (x : State n) (f : State n → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : Bit, f (Function.update x i u) := by
  rw [show ({i} : Finset _) = insert i ∅ from rfl,sum_off_insert (notMem_empty _),off_empty,
    sum_singleton]

theorem eval_bits (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b)
    (ya : y ≠ a) (yb : y ≠ b) (ab : a ≠ b) :
    (∑ z ∈ off {a,b} (plus n), cond (obs G) {a} {t} z *
        (cond (obs G) {y} {t,b} z * ∑ w ∈ off {t} z, cond (obs G) {b} {t} w *
          cond (obs G) {t} {a} w)) =
    blend (rho G t a) (rho G t b) (outcome (rho G t b) (rho G t y) (rho G b y)) := by
  rw [sum_off_insert (show a ∉ ({b} : Finset _) by simp [ab]),sum_at,← blend_calc]
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro s _
  rw [sum_at,pairCond hr,triCond hr,rho_sym G a t]
  simp only [pairCond hr,rho_sym G b t,outcome,X, Function.update_self,
    Function.update_of_ne ta,Function.update_of_ne tb,Function.update_of_ne ya,
    Function.update_of_ne yb,Function.update_of_ne (Ne.symm ab),
    Function.update_of_ne (Ne.symm ta),Function.update_of_ne (Ne.symm tb),
    plus,show spin 0 = 1 from rfl,one_mul,mul_one]

def Identity (G : Graph (N n)) (t y a b : N n) :=
    (rho G t y - eta G t y) * (1 - (rho G t b)^2) =
    rho G t b * (1 - (rho G t a)^2) * (rho G b y - rho G t b * rho G t y)

theorem valid_id (hr : Ranked G r) (f : Fin 4 → N n) (hf : Function.Injective f)
    (hv : Formula.ValidAll G (F.map f) (f 0) (f 1)) : Identity G (f 0) (f 1) (f 2) (f 3) := by
  have tb : f 0 ≠ f 3 := hf.ne (by decide)
  apply blend_id _ _ _ _ _ (((rho_rec hr).support _ _).1) (rho_lt hr tb)
  rw [← eval_bits hr (hf.ne (by decide)) tb (hf.ne (by decide))
    (hf.ne (by decide)) (hf.ne (by decide)),← effect_val hr]
  have v := hv (fun _ => 2) (binary G) (plus n)
  simp only [F,Formula.map, image_insert,image_singleton, Formula.eval_mul,Formula.eval_sum,
    Formula.eval_prob] at v
  exact v

-- The partial covariance of B and Y given T is unchanged by
-- subtracting multiples of T from B and Y.
theorem residual_id (hr : Ranked G r) (ty : t ≠ y) (h : Identity G t y a b) :
    res G t t y * (1 - (rho G t b)^2) =
    rho G t b * (1 - (rho G t a)^2) * (res G t b y - res G t t b * res G t t y) := by
  rw [res_t hr,res_t hr,res,rho_sym G b t]
  have hy : gain G t y = eta G t y := by simp [gain,Ne.symm ty]
  rw [hy]
  unfold Identity at h
  rw [h]
  ring

theorem exclude_dual (hr : Ranked G r) (ty : t ≠ y) (ta : t ≠ a)
    (h : Identity G t y a b) (nt : ¬ Trek (under G {t}) t y)
    (p : Trek G t b) (q : Trek (under G {t}) b y) : False := by
  have e := residual_id hr ty h
  have D := res_rec hr t
  rw [D.zero nt,zero_mul,mul_zero,sub_zero] at e
  exact mul_ne_zero (mul_ne_zero ((rho_rec hr).nz p) (rho_sq hr ta).ne') (D.nz q) e.symm

theorem exclude_direct (hr : Ranked G r) (ty : t ≠ y)
    (h : Identity G t y a b) (no : ¬ Trek G t b) : ¬ Trek (under G {t}) t y := by
  intro k
  have e := residual_id hr ty h
  rw [(rho_rec hr).zero no,zero_mul,zero_mul] at e
  exact mul_ne_zero ((res_rec hr t).nz k) (by norm_num) e

theorem sink (G : Graph (N n)) (b : N n) (ne : b ≠ i) : ¬ Path (under G {b}) b i := by
  intro h
  induction h with
  | here => exact ne rfl
  | @step p q h e ih => exact ih (Ne.symm (by simpa using (mem_sdiff.mp e).2))

theorem root (G : Graph (N n)) (b : N n) (h : Path (bar G {b}) i b) : i = b := by
  by_contra ne
  obtain ⟨p,e,_⟩ := h.last ne
  simp [bar] at e

theorem cuts_comm (G : Graph (N n)) (i j : N n) :
    under (under G {i}) {j} = under (under G {j}) {i} := by
  funext k
  ext p
  simp only [under,mem_sdiff,and_assoc,and_comm,and_left_comm]

theorem in_cut (G : Graph (N n)) (i j : N n) :
    under (bar G {i}) {j} = bar (under G {j}) {i} := by
  funext k
  by_cases h : k = i <;> simp [under,bar,h]

def Universal (G : Graph (N n)) (t y a b : N n) :=
  ∀ H, H.Sub G → Identity H t y a b

-- Isolating B makes the right side of the identity vanish.
-- Every T-Y trek avoiding B in the cut graph would survive.
theorem no_bypass (hr : Ranked G r) (ty : t ≠ y) (tb : t ≠ b) (yb : y ≠ b)
    (h : Universal G t y a b) : ¬ Trek (under (under G {t}) {b}) t y := by
  let J := bar (under G {b}) {b}
  have s : J.Sub G := fun i u e => cutSub G b i (inSub (under G {b}) b i e)
  have no : ¬ Trek J t b := by
    rintro ⟨u,p,q⟩
    have eq := root _ _ q
    subst u
    exact sink G b tb.symm (p.sub (inSub _ _))
  have k := exclude_direct (hr.sub s) ty (h _ s) no
  unfold J at k
  rw [in_cut,cuts_comm] at k
  rintro ⟨u,p,q⟩
  have rk := (hr.sub (cutSub G t)).sub (cutSub _ b)
  exact k ⟨u,p.keep (fun w _ g e => (sink _ _ tb.symm (e ▸ g)).elim) rk,
    q.keep (fun w _ g e => (sink _ _ yb.symm (e ▸ g)).elim) rk⟩

-- Keep the edges into B but cut its outgoing edges. The previous
-- exclusion lets us apply exclude_dual in this subgraph.
theorem no_collider (hr : Ranked G r) (ty : t ≠ y) (ta : t ≠ a)
    (h : Universal G t y a b) (no : ¬ Trek (under (under G {t}) {b}) t y) :
    ¬ (Trek (under (under G {t}) {b}) t b ∧ Trek (under (under G {t}) {b}) y b) := by
  rw [cuts_comm] at no ⊢
  rintro ⟨⟨u,p,q⟩,g⟩
  have s := cutSub G b
  exact exclude_dual (hr.sub s) ty ta (h _ s) no ⟨u,p.sub (cutSub _ _),q.sub (cutSub _ _)⟩ g.flip

-- If T reached B, a confounding trek through B would have B on
-- the Y arm. Cutting the incoming edges of T would keep both the
-- T-to-B and B-to-Y paths, contradicting exclude_dual.
theorem no_desc (hr : Ranked G r) (ty : t ≠ y) (ta : t ≠ a)
    (h : Universal G t y a b) (k : Trek (under G {t}) t y)
    (no : ¬ Trek (under (under G {t}) {b}) t y) : ¬ Path G t b := by
  intro p
  have q : Path (under G {t}) b y := by
    by_contra hn
    obtain ⟨u,e,f⟩ := k
    have rk := hr.sub (cutSub G t)
    exact no ⟨u,e.cut (.inr ⟨p.le hr,rk⟩), f.cut (r := r) (.inl hn)⟩
  have s := inSub G t
  have nt : ¬ Trek (under (bar G {t}) {t}) t y := by
    rintro ⟨u,e,f⟩
    have eq := root _ _ (e.sub (cutSub _ _))
    subst u
    exact sink _ _ ty f
  apply exclude_dual (hr.sub s) ty ta (h _ s) nt
  · exact ⟨t,.here,p.keep (fun _ _ _ _ => rfl) hr⟩
  · rw [in_cut]
    exact ⟨b,.here,q.keep (fun u _ e f => (sink _ _ ty (f ▸ e)).elim) (hr.sub (cutSub G t))⟩

-- Since B is unaffected by intervention, the residual variance
-- at B is one. Factoring the T-Y residual moment through B leaves
-- the squared T-A correlation times two nonzero factors equal to zero.
theorem no_a (hr : Ranked G r) (ty : t ≠ y) (tb : t ≠ b) (yb : y ≠ b)
    (h : Identity G t y a b) (k : Trek (under G {t}) t y)
    (no : ¬ Trek (under (under G {t}) {b}) t y)
    (nc : ¬ (Trek (under (under G {t}) {b}) t b ∧ Trek (under (under G {t}) {b}) y b))
    (nd : ¬ Path G t b) : ¬ Trek G t a := by
  intro ha
  have D := res_rec hr t
  have gb : gain G t b = 0 := by simp [gain,eta_zero hr nd]
  have db : res G t b b = 1 := by simp [res,gb,rho_self hr]
  have tb' : res G t t b = rho G t b := by rw [res_t hr,gb,sub_zero]
  have eq := D.factor db t y tb yb no nc
  rw [tb',D.sym y b] at eq
  have z := residual_id hr ty h
  rw [tb'] at z
  have g : res G t t y * (1 - (rho G t b)^2) * (rho G t a)^2 = 0 := by
    rw [eq] at z ⊢
    linarith only [z]
  exact mul_ne_zero (mul_ne_zero (D.nz k) (rho_sq hr tb).ne')
    (pow_ne_zero _ ((rho_rec hr).nz ha)) g

theorem criterion (hr : Ranked G r) (ty : t ≠ y) (ta : t ≠ a)
    (tb : t ≠ b) (yb : y ≠ b) (h : Universal G t y a b) :
    (DSep (under G {t}) {t} {y} ∅ ∧ (DSep G {y} {b} {t} ∨ DSep G {b} {t} ∅)) ∨
    (DSep G {a} {t} ∅ ∧ t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) := by
  have v := h G (fun _ => Subset.rfl)
  by_cases k : Trek (under G {t}) t y
  · have no := no_bypass hr ty tb yb h
    have nc := no_collider hr ty ta h no
    have nd := no_desc hr ty ta h k no
    have na := no_a hr ty tb yb v k no nc nd
    refine Or.inr ⟨sep0 (fun g => na g.flip),?_,sep1 no nc⟩
    intro e
    obtain ⟨u,hu,p⟩ := anc_path e
    rw [mem_singleton.mp hu] at p
    exact nd p
  · refine Or.inl ⟨sep0 k,?_⟩
    by_cases p : Trek G t b
    · exact Or.inl (sep1aux (fun q => exclude_dual hr ty ta v k p q.flip) (fun q => k q.flip))
    · exact Or.inr (sep0 fun q => p q.flip)

theorem necessary : Formula.Necessary F C := by
  intro n G hG f hf hv
  obtain ⟨r,hr⟩ := hG
  have h : Universal G (f 0) (f 1) (f 2) (f 3) := by
    intro H s
    apply valid_id (r := r) (fun i j e => hr i j (s i e)) f hf
    exact fun card => Formula.Valid.anti s (hv card)
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty]
  exact criterion (r := r) hr (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide)) h

end

end IdTheory.Discovered.Shape38

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape38.F IdTheory.Discovered.Shape38.C :=
  IdTheory.Discovered.Shape38.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape38.F IdTheory.Discovered.Shape38.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape38.necessary

#print axioms IdTheory.Discovered.Shape38.necessary
