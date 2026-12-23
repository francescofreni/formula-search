import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape46

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 3000

/- We test validity on binary signs with positive linear conditional means.
The bound on each edge weight makes every table strictly positive. The value 0
represents the sign +1. We use the validity equation at the all-zero assignment
and allow the edge weights to vary independently. -/

variable {n : ℕ} {G : Graph (Fin n)}
abbrev Bit := Fin 2
abbrev State (n : ℕ) := Fin n → Bit
def s (u : Bit) : ℝ := if u = 0 then 1 else -1
def rev (u : Bit) : Bit := if u = 0 then 1 else 0
theorem casesB : ∀ u : Bit, u = 0 ∨ u = 1 := by decide
@[simp] theorem s0 : s 0 = 1 := rfl
@[simp] theorem s1 : s 1 = -1 := rfl
@[simp] theorem ss (u : Bit) : s u * s u = 1 := by
  rcases casesB u with rfl|rfl <;> simp
@[simp] theorem sr (u : Bit) : s (rev u) = -s u := by
  rcases casesB u with rfl|rfl <;> simp [rev]
@[simp] theorem rr (u : Bit) : rev (rev u) = u := by
  rcases casesB u with rfl|rfl <;> rfl
def flipS (x : State n) : State n := fun i => rev (x i)

structure Wt (n : ℕ) where
  f : Fin n → Fin n → ℝ
  pos : ∀ i j, 0 < f i j
  bd : ∀ i j, f i j ≤ 1 / ((n : ℝ) + 1)

def base (n : ℕ) : Wt n where
  f _ _ := 1 / ((n : ℝ) + 1)
  pos _ _ := one_div_pos.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  bd _ _ := le_rfl

def mu (G : Graph (Fin n)) (w : Wt n) (i : Fin n) (x : State n) :=
  ∑ j ∈ G i, w.f i j * s (x j)

def lin (G : Graph (Fin n)) (w : Wt n) : Model G (fun _ => Bit) where
  cpt i x v := (1 + s v * mu G w i x) / 2
  local_ i x y h := by
    have : mu G w i x = mu G w i y :=
      sum_congr rfl fun j hj => by rw [h j hj]
    rw [this]
  norm i x := by rw [Fin.sum_univ_two, s0, s1]; ring
  pos i x v := by
    have lb : -(1 : ℝ) < s v * mu G w i x := by
      unfold mu
      rw [Finset.mul_sum]
      calc
        _ < ∑ _j ∈ G i, -(1 / ((n : ℝ) + 1)) := by
          rw [sum_const, nsmul_eq_mul, mul_neg, ← mul_div_assoc, mul_one]
          have hc : ((G i).card : ℝ) ≤ n := by
            exact_mod_cast (show (G i).card ≤ n by simpa using card_le_univ (G i))
          have hn := Nat.cast_nonneg (α := ℝ) n
          have := (div_lt_one (show (0:ℝ) < n + 1 by linarith)).mpr
            (show ((G i).card : ℝ) < n + 1 by linarith)
          linarith
        _ ≤ _ := by
          refine sum_le_sum fun j _ => ?_
          rcases casesB v with h|h <;> rcases casesB (x j) with g|g <;>
            rw [h,g] <;> simp only [s0,s1] <;> linarith [w.pos i j,w.bd i j]
    linarith

def Rank (G : Graph (Fin n)) (r : Fin n → ℕ) := ∀ i, ∀ j ∈ G i, r j < r i

variable {r : Fin n → ℕ} {w : Wt n}
def av (P H : State n → ℝ) := ∑ x, P x * H x
def cor (G : Graph (Fin n)) (w : Wt n) (i j : Fin n) :=
  av (lin G w).joint (fun x => s (x i) * s (x j))
def eff (G : Graph (Fin n)) (w : Wt n) (i j : Fin n) :=
  av ((lin G w).doJoint {i} (fun _ => 0)) (fun x => s (x j))

/-- Integrate a sign against a function of earlier variables. The same elimination
works after intervention as long as the sign itself is not fixed. -/
theorem center (hr : Rank G r) (w : Wt n) (X : Finset (Fin n)) (i : Fin n)
    (hi : i ∉ X) (H : State n → ℝ)
    (hH : ∀ x j u, r i ≤ r j → H (Function.update x j u) = H x) :
    av ((lin G w).doJoint X (fun _ => 0)) (fun x => s (x i) * H x) =
    ∑ j ∈ G i, w.f i j * av ((lin G w).doJoint X (fun _ => 0))
      (fun x => s (x j) * H x) := by
  let M := lin G w
  let z : State n := fun _ => 0
  let D := fun x : State n => (s (x i) - mu G w i x) * H x
  have key : ∀ U : Finset (Fin n), i ∈ U →
      ∑ x ∈ off U z, (∏ j ∈ U, M.cpt j x (x j)) * D x = 0 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hu
      obtain ⟨m, hm, hmax⟩ := U.exists_max_image r ⟨_,hu⟩
      have hmi := hmax i hu
      have hmU := notMem_erase m U
      have child : ∀ j ∈ U, ∀ k ∈ G j, k ≠ m := by
        rintro j hj k hk rfl
        exact (hr j k hk).not_ge (hmax j hj)
      rw [← insert_erase hm, sum_off_insert hmU]
      have eq : ∀ x : State n, ∀ u : Bit,
          (∏ j ∈ insert m (U.erase m), M.cpt j (Function.update x m u)
             (Function.update x m u j)) =
          M.cpt m x u * ∏ j ∈ U.erase m, M.cpt j x (x j) := by
        intro x u
        rw [prod_insert hmU, Function.update_self]
        congr 1
        · exact congrFun (M.local_ m _ _ fun k hk =>
            Function.update_of_ne (child m hm k hk) _ _) u
        · refine prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (ne_of_mem_erase hj)]
          exact congrFun (M.local_ j _ _ fun k hk =>
            Function.update_of_ne (child j (mem_of_mem_erase hj) k hk) _ _) _
      have em : ∀ x : State n, ∀ u, mu G w i (Function.update x m u) = mu G w i x :=
        fun x u => sum_congr rfl fun j hj => by rw [Function.update_of_ne (child i hu j hj)]
      simp only [eq]
      by_cases he : i = m
      · subst m
        refine sum_eq_zero fun x _ => ?_
        simp only [Fin.sum_univ_two, D, hH _ _ _ hmi, em, Function.update_self, s0, s1]
        have cp : ∀ u, M.cpt i x u = (1 + s u * mu G w i x) / 2 := fun _ => rfl
        rw [cp,cp,s0,s1]
        ring
      · refine Eq.trans ?_ (ih _ (erase_ssubset hm) (mem_erase.mpr ⟨he, hu⟩))
        refine sum_congr rfl fun x _ => ?_
        have hd : ∀ u, D (Function.update x m u) = D x := by
          intro u
          simp only [D, em, hH _ _ _ hmi, Function.update_of_ne he]
        simp only [hd, ← sum_mul, M.norm, one_mul]
  have h : av (M.doJoint X z) D = 0 := by
    rw [← key (univ \ X) (by simp [hi])]
    simp only [av, Model.doJoint, off, sum_filter, mem_sdiff, mem_univ, true_and,
      not_not, ite_mul, zero_mul]
  change av (M.doJoint X z) _ = ∑ j ∈ G i, w.f i j * av (M.doJoint X z) _
  unfold av
  simp only [mul_sum]
  rw [sum_comm (s := G i)]
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib, ← h]
  refine sum_congr rfl fun x _ => ?_
  simp only [D, mu, sub_mul, mul_sub, sum_mul, mul_sum]
  congr 1
  exact sum_congr rfl fun j _ => by ring

theorem total (hr : Rank G r) (w : Wt n) : ∑ x, (lin G w).joint x = 1 := by
  simpa only [Model.doJoint_empty] using
    (lin G w).sum_doJoint ⟨r,hr⟩ ∅ (fun _ => 0)

theorem diag (hr : Rank G r) (w : Wt n) (i : Fin n) : cor G w i i = 1 := by
  simp only [cor,av,ss,mul_one,total hr]

theorem csym (G : Graph (Fin n)) (w : Wt n) (i j : Fin n) :
    cor G w i j = cor G w j i := by
  exact sum_congr rfl fun x _ => by simp only [mul_comm (s (x i))]

theorem crec (hr : Rank G r) (w : Wt n) {i j : Fin n} (hne : i ≠ j) (le : r j ≤ r i) :
    cor G w i j = ∑ k ∈ G i, w.f i k * cor G w k j := by
  -- Ranks may tie. Eliminate the first endpoint before the other by refining the rank.
  let f := fun k => 2 * r k + if k = i then 1 else 0
  have hf : Rank G f := by
    intro k l h
    have := hr k l h
    unfold f
    split_ifs <;> omega
  have hj : f j < f i := by simp [f,hne.symm]; omega
  have hh : ∀ x : State n, ∀ k u, f i ≤ f k →
      s (Function.update x k u j) = s (x j) :=
    fun _ k _ hk => by rw [Function.update_of_ne (show j ≠ k by rintro rfl; omega)]
  simpa only [Model.doJoint_empty,cor] using
    center hf w ∅ i (notMem_empty _) (fun x => s (x j)) hh

theorem erec (hr : Rank G r) (w : Wt n) {i j : Fin n} (hne : j ≠ i) :
    eff G w i j = ∑ k ∈ G j, w.f j k * eff G w i k := by
  simpa only [mul_one,eff] using
    center hr w {i} j (by simpa) (fun _ => 1) (fun _ _ _ _ => rfl)

theorem ediag (hr : Rank G r) (w : Wt n) (i : Fin n) : eff G w i i = 1 := by
  rw [eff,av, ← (lin G w).sum_doJoint ⟨r,hr⟩ {i} (fun _ => 0)]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x i = 0 <;> simp [Model.doJoint,e]

/- Simultaneous sign reversal preserves the observational law. Averaging over
the two assignments cancels the odd terms in each of the first three margins. -/
def SymP (P : State n → ℝ) := ∀ x, P (flipS x) = P x
theorem symLin (G : Graph (Fin n)) (w : Wt n) : SymP (lin G w).joint := by
  intro x
  refine prod_congr rfl fun i _ => ?_
  have e : mu G w i (flipS x) = -mu G w i x := by
    simp [mu,flipS,sum_neg_distrib]
  change (1 + s (rev (x i)) * mu G w i (flipS x)) / 2 =
    (1 + s (x i) * mu G w i x) / 2
  rw [e,sr,neg_mul_neg]

theorem symSum {P : State n → ℝ} (hp : SymP P) (H : State n → ℝ) :
    av P H = ∑ x, P x * ((H x + H (flipS x))/2) := by
  have e : av P H = ∑ x, P x * H (flipS x) := by
    symm
    refine sum_nbij' flipS flipS (by simp) (by simp) ?_ ?_ ?_
    · intro x _; funext i; simp [flipS]
    · intro x _; funext i; simp [flipS]
    · intro x _; rw [hp]
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
  unfold av at e ⊢
  linarith

def hit (a b : Bit) : ℝ := if a = b then 1 else 0
theorem hit_eq (a b : Bit) : hit a b = (1 + s a * s b) / 2 := by
  rcases casesB a with rfl|rfl <;> rcases casesB b with rfl|rfl <;> norm_num [hit]

theorem m1 (hr : Rank G r) (w : Wt n) (i : Fin n) (x : State n) :
    marg (lin G w).joint {i} x = 1/2 := by
  have e : marg (lin G w).joint {i} x = av (lin G w).joint (fun z => hit (z i) (x i)) := by
    simp [marg, av, sum_filter, hit]
  rw [e,symSum (symLin G w), ← total hr w, sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp only [hit_eq,flipS,sr]; ring

theorem m2 (hr : Rank G r) (w : Wt n) (i j : Fin n) (x : State n) :
    marg (lin G w).joint {i,j} x =
      (1 + s (x i) * s (x j) * cor G w i j)/4 := by
  have e : marg (lin G w).joint {i,j} x =
      av (lin G w).joint (fun z => hit (z i) (x i) * hit (z j) (x j)) := by
    simp only [marg, av, sum_filter, mem_insert, forall_eq_or_imp, mem_singleton,
      forall_eq, hit]
    refine sum_congr rfl fun z _ => ?_
    by_cases hi : z i = x i <;> by_cases hj : z j = x j <;> simp [hi,hj]
  rw [e,symSum (symLin G w), ← total hr w]
  simp only [cor,av,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp only [hit_eq,flipS,sr]; ring

theorem m3 (hr : Rank G r) (w : Wt n) (i j k : Fin n) (x : State n) :
    marg (lin G w).joint {i,j,k} x =
      (1 + s (x i) * s (x j) * cor G w i j + s (x i) * s (x k) * cor G w i k +
        s (x j) * s (x k) * cor G w j k)/8 := by
  have e : marg (lin G w).joint {i,j,k} x =
      av (lin G w).joint (fun z => hit (z i) (x i) * hit (z j) (x j) * hit (z k) (x k)) := by
    simp only [marg, av, sum_filter, mem_insert, forall_eq_or_imp, mem_singleton,
      forall_eq, hit]
    refine sum_congr rfl fun z _ => ?_
    by_cases hi : z i = x i <;> by_cases hj : z j = x j <;> by_cases hk : z k = x k <;>
      simp [hi,hj,hk]
  rw [e,symSum (symLin G w), ← total hr w]
  simp only [cor,av,mul_sum,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun z _ => ?_
  simp only [hit_eq,flipS,sr]; ring

theorem mpos (G : Graph (Fin n)) (w : Wt n) (U : Finset (Fin n)) (x : State n) :
    0 < marg (lin G w).joint U x := by
  have p : ∀ z, 0 < (lin G w).joint z :=
    fun _ => prod_pos fun j _ => (lin G w).pos j _ _
  exact marg_pos (fun z => (p z).le) U (p x)

theorem cbound (hr : Rank G r) (w : Wt n) {i j : Fin n} (h : i ≠ j) :
    0 < 1 - cor G w i j := by
  have p := mpos G w {i,j} (fun k => if k = i then 0 else 1)
  rw [m2 hr] at p
  simp [h.symm] at p
  linarith

theorem margEff (hr : Rank G r) (w : Wt n) (t y : Fin n) :
    (lin G w).effect t y (fun _ => 0) = (1 + eff G w t y) / 2 := by
  unfold Model.effect marg eff av
  rw [sum_filter, ← (lin G w).sum_doJoint ⟨r,hr⟩ {t} (fun _ => 0),
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rcases casesB (x y) with h|h <;> simp [h]

theorem pairAB (hr : Rank G r) (w : Wt n) (t a b : Fin n) (x : State n) (ht : x t = 0) :
    cond (lin G w).joint {a} {t,b} x * cond (lin G w).joint {b} {t} x =
      (1 + s (x a) * cor G w t a + s (x a) * s (x b) * cor G w a b +
        s (x b) * cor G w t b)/4 := by
  rw [mul_comm,pair_comm t b,cond_mul_cond _ _ _ _ _ (mpos G w _ _).ne',
    pair_comm b t, m1 hr, m3 hr, ht,s0,csym G w a t]
  ring

theorem pairT (hr : Rank G r) (w : Wt n) (t b : Fin n) (x : State n) :
    cond (lin G w).joint {t} {b} x = (1 + s (x t)*s (x b)*cor G w t b)/2 := by
  rw [cond, ← insert_eq,m1 hr,m2 hr]; ring

theorem pairY (hr : Rank G r) (w : Wt n) (t a y : Fin n) (x : State n) (hy : x y = 0) :
    cond (lin G w).joint {y} {t,a} x * (1 - cor G w t a ^ 2) =
    ((1 - cor G w t a ^ 2) + s (x t) * (cor G w t y - cor G w t a * cor G w a y) +
     s (x a) * (cor G w a y - cor G w t a * cor G w t y))/2 := by
  rw [cond, ← insert_eq,div_mul_eq_mul_div, div_eq_iff (mpos G w _ _).ne',
    m3 hr,m2 hr,hy,s0,csym G w y t,csym G w y a]
  rcases casesB (x t) with h|h <;> rcases casesB (x a) with e|e <;> rw [h,e] <;>
    simp only [s0,s1] <;> ring

theorem off_one (t : Fin n) (x : State n) (H : State n → ℝ) :
    ∑ z ∈ off {t} x, H z =
      ∑ u : Bit, H (Function.update x t u) := by
  simpa only [off_empty,sum_singleton,insert_empty_eq] using
    sum_off_insert (notMem_empty t) x H

theorem off_two {a b : Fin n} (h : a ≠ b) (x : State n) (H : State n → ℝ) :
    ∑ z ∈ off {a,b} x, H z =
      ∑ v : Bit, ∑ u : Bit, H (Function.update (Function.update x b v) a u) := by
  rw [sum_off_insert (show a ∉ ({b} : Finset _) by simp [h])]
  rw [show ({b} : Finset _) = insert b ∅ from rfl, sum_off_insert (notMem_empty b), off_empty, sum_singleton]

theorem evalS (P : State n → ℝ) (S : Finset (Fin n)) (f : Formula (Fin n)) (x : State n) :
    (Formula.sum S f).eval P x = ∑ z ∈ off S x, f.eval P z := rfl

/-- The moment identity obtained by clearing the denominator in the conditional
of Y given T and A. All terms involving the A-B correlation cancel. -/
def Good (G : Graph (Fin n)) (t y a b : Fin n) :=
  ∀ w : Wt n,
    (1 - cor G w t b ^ 2) * (cor G w t y - cor G w t a * cor G w a y) =
    (1 - cor G w t a ^ 2) * (cor G w t y - eff G w t y)

theorem ident (hr : Rank G r) (R : Fin 4 → Fin n)
    (inj : Function.Injective R)
    (hv : Formula.ValidAll G (F.map R) (R 0) (R 1)) :
    Good G (R 0) (R 1) (R 2) (R 3) := by
  intro w
  have v := hv (fun _ => 2) (lin G w) (fun _ => 0)
  have ab : R 2 ≠ R 3 := inj.ne (by decide)
  have ta : R 0 ≠ R 2 := inj.ne (by decide)
  have tb : R 0 ≠ R 3 := inj.ne (by decide)
  have ya : R 1 ≠ R 2 := inj.ne (by decide)
  have yb : R 1 ≠ R 3 := inj.ne (by decide)
  have yt : R 1 ≠ R 0 := inj.ne (by decide)
  simp only [F,Formula.map,image_insert,image_singleton,evalS,
    Formula.eval_mul,Formula.eval_prob,off_two ab,off_one,margEff hr] at v
  have e := congrArg (fun z => z * (1 - cor G w (R 0) (R 2) ^ 2)) v
  simp (disch := simp [ta,tb,ya,yb,yt]) only [← mul_assoc,pairAB hr] at e
  simp (disch := simp [ta,tb,ya,yb,yt]) only [sum_mul,mul_assoc, pairY hr, pairT hr,
    Function.update_self,Function.update_of_ne ab.symm,Function.update_of_ne ta.symm,
    Function.update_of_ne tb.symm] at e
  simp only [Fin.sum_univ_two,s0,s1] at e
  linarith only [e]

variable {i j k t a b y : Fin n}

/- A fork is a pair of paths from one node. Either path may have length zero. -/
inductive Path (G : Graph (Fin n)) (i : Fin n) : Fin n → Prop
  | refl : Path G i i
  | step {j k : Fin n} : Path G i j → j ∈ G k → Path G i k

def Fork (G : Graph (Fin n)) (i j : Fin n) := ∃ k, Path G k i ∧ Path G k j

theorem Fork.sym (h : Fork G i j) : Fork G j i := by
  obtain ⟨k,h1,h2⟩ := h; exact ⟨k,h2,h1⟩

theorem Path.rank (hr : Rank G r) (h : Path G i j) : r i ≤ r j := by
  induction h with
  | refl => exact le_rfl
  | step h e ih => exact ih.trans (hr _ _ e).le

theorem Path.strict (hr : Rank G r) (h : Path G i j) (ne : i ≠ j) : r i < r j := by
  cases h with
  | refl => contradiction
  | step h e => exact lt_of_le_of_lt (h.rank hr) (hr _ _ e)

theorem Path.sub {H : Graph (Fin n)} (sub : G.Sub H) (h : Path G i j) : Path H i j := by
  induction h with
  | refl => exact .refl
  | step h e ih => exact ih.step (sub _ e)

theorem Fork.sub {H : Graph (Fin n)} (sub : G.Sub H) (h : Fork G i j) : Fork H i j := by
  obtain ⟨k,h1,h2⟩ := h; exact ⟨k,h1.sub sub,h2.sub sub⟩

theorem Path.trans (p : Path G i j) (q : Path G j k) : Path G i k := by
  induction q with
  | refl => exact p
  | step h e ih => exact ih.step e

theorem pAnc {S : Finset (Fin n)} (hi : i ∈ ancestors G S) :
    ∃ j ∈ S, Path G i j := by
  unfold ancestors at hi
  generalize Fintype.card (Fin n) = d at hi
  induction d generalizing i with
  | zero => exact ⟨i,hi,.refl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply'] at hi
    simp only [addParents,mem_union,mem_filter] at hi
    rcases hi with h|h
    · exact ih h
    obtain ⟨k,hk,e⟩ := h.2
    obtain ⟨j,hj,p⟩ := ih hk
    exact ⟨j,hj,(Path.step .refl e).trans p⟩

/-- After cutting outgoing edges from Z, suppose i shares no ancestor with
j or any member of Z. In the ancestral moral graph, an edge outside Z
preserves the property of reaching i in the cut graph. -/
theorem sepOf {Z : Finset (Fin n)} (xi : i ∉ Z) (xj : j ∉ Z)
    (h : ¬ Fork (under G Z) i j)
    (hz : ∀ z ∈ Z, ¬ Fork (under G Z) i z) : DSep G {i} {j} Z := by
  let H := under G Z
  let P := fun k => Path H k i
  let Q := fun k => ∃ v ∈ insert j Z, Path H k v
  have ex : ∀ k, P k → Q k → False := by
    rintro k p ⟨v,hv,q⟩
    rcases mem_insert.mp hv with rfl|h'
    · exact h ⟨k,p,q⟩
    · exact hz v h' ⟨k,p,q⟩
  let S := ({i} : Finset _) ∪ {j} ∪ Z
  have cover : ∀ k ∈ ancestors G S, P k ∨ Q k := by
    intro k hk
    obtain ⟨v,hv,p⟩ := pAnc hk
    have aux : ∀ u v, Path G u v → ∀ l, Path H l u →
        ∃ m ∈ insert v Z, Path H l m := by
      intro u v path l pl
      induction path with
      | refl => exact ⟨_,mem_insert_self _ _,pl⟩
      | @step a b path edge ih =>
        obtain ⟨m,hm,pm⟩ := ih
        rcases mem_insert.mp hm with rfl|hm
        · by_cases z : m ∈ Z
          · exact ⟨_,mem_insert_of_mem z,pm⟩
          exact ⟨b,mem_insert_self _ _,pm.step (mem_sdiff.mpr ⟨edge,z⟩)⟩
        exact ⟨_,mem_insert_of_mem hm,pm⟩
    obtain ⟨m,hm,pm⟩ := aux _ _ p k .refl
    have hm' : m = i ∨ m ∈ insert j Z := by
      simp only [S,mem_union,mem_singleton,mem_insert] at hv hm ⊢
      rcases hm with rfl|h1 <;> tauto
    rcases hm' with rfl|e
    · exact .inl pm
    · exact .inr ⟨m,e,pm⟩
  have edge : ∀ {u v}, u ∉ Z → v ∈ ancestors G S → u ∈ G v → (P u ↔ P v) := by
    intro u v hu hv he
    have pa : Path H u v := .step .refl (mem_sdiff.mpr ⟨he,hu⟩)
    refine ⟨fun pu => ?_, fun pv => pa.trans pv⟩
    rcases cover v hv with p|⟨l,hl,q⟩
    · exact p
    · exact (ex u pu ⟨l,hl,pa.trans q⟩).elim
  have adj : ∀ {u v}, u ∉ Z → v ∉ Z → moralAdj G (ancestors G S) u v → (P u ↔ P v) := by
    rintro u v hu hv ⟨au,av,e|e|⟨l,hl,eu,ev⟩⟩
    · exact (edge hv au e).symm
    · exact edge hu av e
    · exact (edge hu hl eu).trans (edge hv hl ev).symm
  have reach : ∀ u v, u ∉ Z → ¬ (P u ↔ P v) →
      Disjoint ((addNeighbours G (ancestors G S) Z)^[Fintype.card (Fin n)]
        ({u} \ Z)) ({v} \ Z) := by
    intro u v hu ne
    have aux : ∀ d k, k ∈ (addNeighbours G (ancestors G S) Z)^[d] ({u} \ Z) →
        k ∉ Z ∧ (P u ↔ P k) := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have eq := mem_singleton.mp (mem_sdiff.mp hk).1
        subst k; exact ⟨hu,Iff.rfl⟩
      | succ d ih =>
        intro k hk
        rw [Function.iterate_succ_apply'] at hk
        simp only [addNeighbours,mem_union,mem_filter] at hk
        rcases hk with h'|h'
        · exact ih _ h'
        obtain ⟨nk,l,hl,e⟩ := h'.2
        exact ⟨nk,(ih _ hl).2.trans (adj (ih _ hl).1 nk e)⟩
    apply disjoint_left.mpr
    intro k hk hv
    have eq := mem_singleton.mp (mem_sdiff.mp hv).1
    subst k
    exact ne (aux _ _ hk).2
  have nv : ¬ P j := fun p => h ⟨j,p,.refl⟩
  refine ⟨reach i j xi (fun e => nv (e.mp .refl)), ?_⟩
  unfold DSepDir
  rw [union_comm ({j} : Finset _) {i}]
  exact reach j i xj (fun e => nv (e.mpr .refl))

theorem sep0 (h : ¬ Fork G i j) : DSep G {i} {j} ∅ :=
  sepOf (notMem_empty _) (notMem_empty _) (by simpa) (by simp)

theorem sep1 (hi : i ≠ k) (hj : j ≠ k)
    (h : ¬ Fork (under G {k}) i j) (hz : ¬ Fork (under G {k}) i k) :
    DSep G {i} {j} {k} :=
  sepOf (by simp [hi]) (by simp [hj]) h (by simpa)

theorem Rank.sub {H : Graph (Fin n)} (hr : Rank G r) (h : H.Sub G) : Rank H r :=
  fun i j e => hr i j (h i e)
theorem subU (G : Graph (Fin n)) (i : Fin n) : (under G {i}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1
theorem subB (G : Graph (Fin n)) (i : Fin n) : (bar G {i}).Sub G := by
  intro j
  unfold bar
  split <;> simp

theorem pairInd (r : Fin n → ℕ) (P : Fin n → Fin n → Prop)
    (self : ∀ i, P i i) (sym : ∀ i j, P i j → P j i)
    (step : ∀ i j, i ≠ j → r j ≤ r i → (∀ k, r k < r i → P k j) → P i j)
    (i j : Fin n) : P i j := by
  generalize hd : r i + r j = d
  induction d using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    by_cases h : i = j
    · subst i; exact self _
    rcases le_total (r j) (r i) with le|le
    · exact step i j h le fun k hk => ih _ (by omega : r k + r j < d) _ _ rfl
    · exact sym _ _ (step j i (Ne.symm h) le fun k hk => ih _ (by omega : r k + r i < d) _ _ rfl)

theorem forkStep (hr : Rank G r) (ne : i ≠ j) (le : r j ≤ r i) :
    Fork G i j ↔ ∃ k ∈ G i, Fork G k j := by
  constructor
  · rintro ⟨l,p,q⟩
    cases p with
    | refl => exact ((q.strict hr ne).not_ge le).elim
    | step p e => exact ⟨_,e,_,p,q⟩
  · rintro ⟨k,e,l,p,q⟩
    exact ⟨l,p.step e,q⟩

/-- Positive weights make the correlation strictly positive exactly when
the endpoints have a common ancestor. -/
theorem cprops (hr : Rank G r) (w : Wt n) (i j : Fin n) :
    0 ≤ cor G w i j ∧ (0 < cor G w i j ↔ Fork G i j) := by
  apply pairInd r _ _ _ _ i j
  · intro l
    rw [diag hr]
    exact ⟨by norm_num,⟨fun _ => ⟨l,.refl,.refl⟩,fun _ => by norm_num⟩⟩
  · intro i j h
    rw [csym]
    exact ⟨h.1,h.2.trans ⟨Fork.sym,Fork.sym⟩⟩
  · intro i j ne le ih
    rw [crec hr w ne le, forkStep hr ne le]
    have hn : ∀ k ∈ G i, 0 ≤ w.f i k * cor G w k j :=
      fun k hk => mul_nonneg (w.pos i k).le (ih k (hr _ _ hk)).1
    refine ⟨sum_nonneg hn,?_,?_⟩
    · intro hp
      by_contra h
      exact hp.ne' (sum_eq_zero fun k hk => mul_eq_zero_of_right _ (le_antisymm
        (le_of_not_gt fun p => h ⟨k,hk,(ih k (hr _ _ hk)).2.mp p⟩)
        (ih k (hr _ _ hk)).1))
    · rintro ⟨k,hk,p⟩
      exact sum_pos' hn ⟨k,hk,mul_pos (w.pos _ _) ((ih k (hr _ _ hk)).2.mpr p)⟩

theorem cn (hr : Rank G r) (w : Wt n) (i j : Fin n) : 0 ≤ cor G w i j :=
  (cprops hr w i j).1
theorem cp (hr : Rank G r) (w : Wt n) {i j : Fin n} :
    0 < cor G w i j ↔ Fork G i j := (cprops hr w i j).2

theorem csmall (hr : Rank G r) (w : Wt n) (ne : i ≠ j) :
    0 < 1 - cor G w i j ^ 2 := by
  have p := mul_pos (cbound hr w ne) (show 0 < 1 + cor G w i j by linarith [cn hr w i j])
  linarith

theorem en (hr : Rank G r) (w : Wt n) (i j : Fin n) : 0 ≤ eff G w i j := by
  induction j using (measure r).wf.induction with
  | h j ih =>
    by_cases ne : j = i
    · rw [ne,ediag hr]; norm_num
    rw [erec hr w ne]
    exact sum_nonneg fun k hk => mul_nonneg (w.pos _ _).le (ih k (hr _ _ hk))

theorem ep (hr : Rank G r) (w : Wt n) {i j : Fin n} :
    0 < eff G w i j ↔ Path G i j := by
  induction j using (measure r).wf.induction with
  | h j ih =>
    by_cases ne : j = i
    · subst j; rw [ediag hr]; exact ⟨fun _ => .refl, fun _ => by norm_num⟩
    rw [erec hr w ne]
    constructor
    · intro hp
      by_contra h
      apply hp.ne'
      exact sum_eq_zero fun k hk => mul_eq_zero_of_right _ (le_antisymm
        (le_of_not_gt fun p => h (((ih k (hr _ _ hk)).mp p).step hk)) (en hr w i k))
    · intro path
      cases path with
      | refl => contradiction
      | step p e =>
        exact sum_pos' (fun k _ => mul_nonneg (w.pos _ _).le (en hr w i k))
          ⟨_,e,mul_pos (w.pos _ _) ((ih _ (hr _ _ e)).mpr p)⟩

theorem early (hr : Rank G r) (w : Wt n) (ne : j ≠ i) (le : r j ≤ r i) :
    eff G w i j = 0 :=
  le_antisymm (le_of_not_gt fun p => (((ep hr w).mp p).strict hr ne.symm).not_ge le)
    (en hr w i j)

def gap (G : Graph (Fin n)) (w : Wt n) (i j : Fin n) := cor G w i j - eff G w i j

theorem gapRec (hr : Rank G r) (w : Wt n) (lt : r i < r j) :
    gap G w i j = ∑ k ∈ G j, w.f j k * gap G w i k := by
  have ne : j ≠ i := fun e => by rw [e] at lt; omega
  rw [gap,csym,crec hr w ne lt.le,erec hr w ne, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [gap,csym G w i k,mul_sub]

theorem gapSelf (hr : Rank G r) (w : Wt n) (i : Fin n) : gap G w i i = 0 := by
  rw [gap,diag hr,ediag hr,sub_self]

theorem gn (hr : Rank G r) (w : Wt n) (i j : Fin n) : 0 ≤ gap G w i j := by
  induction j using (measure r).wf.induction with
  | h j ih =>
    by_cases ne : j = i
    · rw [ne,gapSelf hr]
    rcases lt_or_ge (r i) (r j) with lt|le
    · rw [gapRec hr w lt]
      exact sum_nonneg fun k hk => mul_nonneg (w.pos _ _).le (ih k (hr _ _ hk))
    · rw [gap,early hr w ne le,sub_zero]; exact cn hr w i j

theorem prePath (hr : Rank G r) (p : Path G i j) (le : r j ≤ r k) :
    Path (under G {k}) i j := by
  induction p with
  | refl => exact .refl
  | @step a b p e ih =>
    have lt := lt_of_lt_of_le (hr _ _ e) le
    have ne : a ≠ k := by rintro rfl; omega
    exact (ih lt.le).step (mem_sdiff.mpr ⟨e,by simpa⟩)

/-- The excess of the correlation over the intervention response detects
a common ancestor after all edges out of the first endpoint are cut. -/
theorem gp (hr : Rank G r) (w : Wt n) (ne : i ≠ j) :
    0 < gap G w i j ↔ Fork (under G {i}) i j := by
  induction j using (measure r).wf.induction with
  | h j ih =>
    rcases lt_or_ge (r i) (r j) with lt|le
    · rw [gapRec hr w lt, show Fork (under G {i}) i j ↔ Fork (under G {i}) j i from
        ⟨Fork.sym,Fork.sym⟩, forkStep (hr.sub (subU G i)) ne.symm lt.le]
      constructor
      · intro hp
        by_contra h
        apply hp.ne'
        refine sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_
        by_cases e : i = k
        · rw [← e,gapSelf hr]
        exact le_antisymm (le_of_not_gt fun p => h ⟨k,mem_sdiff.mpr ⟨hk,by simp [Ne.symm e]⟩,
          ((ih k (hr _ _ hk) e).mp p).sym⟩) (gn hr w i k)
      · rintro ⟨k,hk,p⟩
        obtain ⟨e,nk⟩ := mem_sdiff.mp hk
        exact sum_pos' (fun k _ => mul_nonneg (w.pos _ _).le (gn hr w i k))
          ⟨k,e,mul_pos (w.pos _ _) ((ih k (hr _ _ e) (Ne.symm (by simpa using nk))).mpr p.sym)⟩
    · rw [gap,early hr w ne.symm le,sub_zero,cp hr]
      refine ⟨?_, Fork.sub (subU G i)⟩
      rintro ⟨k,p,q⟩
      exact ⟨k,prePath hr p le_rfl, prePath hr q le⟩

theorem gapZero (hr : Rank G r) (w : Wt n) (ne : i ≠ j)
    (no : ¬ Fork (under G {i}) i j) : gap G w i j = 0 :=
  le_antisymm (le_of_not_gt fun p => no ((gp hr w ne).mp p)) (gn hr w i j)

/-- When the treatment response at i equals its correlation with treatment,
the correlation of i and j includes both the directed response from i and
the contribution from treatment's excess correlation with j. -/
theorem wLower (hr : Rank G r) (w : Wt n) (t i j : Fin n)
    (z : gap G w t i = 0) :
    eff G w i j + eff G w t i * gap G w t j ≤ cor G w i j := by
  generalize hd : r i + r j = d
  induction d using Nat.strong_induction_on generalizing i j with
  | ind d ih =>
    by_cases et : i = t
    · subst i
      rw [ediag hr,gap]
      linarith
    by_cases ej : i = j
    · subst j
      rw [z,diag hr,ediag hr]; simp
    rcases lt_or_ge (r t) (r i) with ti|ti
    · rcases lt_or_ge (r i) (r j) with ij|ij
      · rw [erec hr w (Ne.symm ej), gapRec hr w (lt_trans ti ij),csym,
          crec hr w (Ne.symm ej) ij.le, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun k hk => ?_
        have lt := hr _ _ hk
        have sub := ih (r i + r k) (by omega) i k z rfl
        rw [csym G w k i, mul_left_comm (eff G w t i), ← mul_add]
        exact mul_le_mul_of_nonneg_left sub (w.pos _ _).le
      · rw [early hr w (Ne.symm ej) ij,zero_add,erec hr w et,crec hr w ej ij,sum_mul]
        rw [gapRec hr w ti] at z
        have hn : ∀ k ∈ G i, 0 ≤ w.f i k * gap G w t k :=
          fun k _ => mul_nonneg (w.pos _ _).le (gn hr w _ _)
        refine sum_le_sum fun k hk => ?_
        have lt := hr _ _ hk
        have zk := (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp z k hk)).resolve_left
          (w.pos i k).ne'
        have sub := ih (r k + r j) (by omega) k j zk rfl
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans (le_add_of_nonneg_left (en hr w _ _)) sub)
          (w.pos _ _).le
    · rw [early hr w et ti,zero_mul,add_zero]
      exact sub_nonneg.mp (gn hr w i j)

theorem through (hr : Rank G r) (w : Wt n) (ta : t ≠ a)
    (no : ¬ Path (bar G {a}) t y) :
    eff G w t y ≤ eff G w t a * eff G w a y := by
  induction y using (measure r).wf.induction with
  | h y ih =>
    have ne : y ≠ t := by rintro rfl; exact no .refl
    by_cases eq : y = a
    · subst y; rw [ediag hr,mul_one]
    rw [erec hr w ne, erec hr w eq, mul_sum]
    refine sum_le_sum fun k hk => ?_
    have e : k ∈ bar G {a} y := by simpa [bar,eq]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ih k (hr _ _ hk) (fun p => no (p.step e))) (w.pos _ _).le

theorem Path.keep (p : Path (under G {a}) i j) (ne : j ≠ a) :
    Path (bar G {a}) i j := by
  induction p with
  | refl => exact .refl
  | @step k l p e ih =>
    obtain ⟨e,nk⟩ := mem_sdiff.mp e
    exact (ih (by simpa using nk)).step (by simpa [bar,ne])

theorem Path.keepRoot (hr : Rank G r) (p : Path G t j) :
    Path (bar G {t}) t j := by
  induction p with
  | refl => exact .refl
  | @step k l p e ih =>
    have h := lt_of_le_of_lt (p.rank hr) (hr _ _ e)
    have ne : l ≠ t := by rintro rfl; omega
    exact ih.step (by simpa [bar,ne])

theorem rootOnly (emp : G i = ∅) (p : Path G k i) : k = i := by
  cases p with
  | refl => rfl
  | step _ e => simp [emp] at e

theorem noBack (emp : G t = ∅) (ty : t ≠ y) : ¬ Fork (under G {t}) t y := by
  rintro ⟨k,p,q⟩
  have h := rootOnly emp (p.sub (subU G t))
  subst k
  induction q with
  | refl => contradiction
  | step q e ih =>
    exact ih (Ne.symm (by simpa using (mem_sdiff.mp e).2))

/-- Make both A and T roots. The moment identity forces the response from
T to Y to vanish, excluding a directed path avoiding A. -/
theorem noDirect (hr : Rank G r) (ta : t ≠ a) (ty : t ≠ y) (tb : t ≠ b)
    (hg : Good (bar (bar G {a}) {t}) t y a b) : ¬ Path (bar G {a}) t y := by
  let H := bar (bar G {a}) {t}
  have ha := hr.sub (subB G a)
  have hh : Rank H r := ha.sub (subB _ t)
  let w := base n
  have rt : H t = ∅ := by simp [H,bar]
  have ra : H a = ∅ := by simp [H,bar]
  have z : cor H w t a = 0 := by
    refine le_antisymm (le_of_not_gt fun hp => ?_) (cn hh w t a)
    obtain ⟨k,p,q⟩ := (cp hh w).mp hp
    exact ta ((rootOnly rt p).symm.trans (rootOnly ra q))
  have e := hg w
  have back := gapZero hh w ty (noBack rt ty)
  rw [gap] at back
  rw [back,z,zero_mul,sub_zero,mul_zero] at e
  have zero := (mul_eq_zero.mp e).resolve_left (csmall hh w tb).ne'
  intro p
  have pos := (ep hh w).mpr (p.keepRoot ha)
  change cor H w t y = 0 at zero
  linarith

theorem noArm (hr : Rank G r) (ty : t ≠ y) (ta : t ≠ a) (ya : y ≠ a) (tb : t ≠ b)
    (hg : Good G t y a b) (no : ¬ Path (bar G {a}) t y)
    (back : ¬ Fork (under G {t}) t y) :
    Fork G t a → ¬ Fork (under G {a}) a y := by
  intro f h
  let w := base n
  have e := hg w
  have g := gapZero hr w ty back
  unfold gap at g
  rw [g,mul_zero] at e
  have eq := (mul_eq_zero.mp e).resolve_left (csmall hr w tb).ne'
  have pos := (cp hr w).mpr f
  have le := through hr w ta no
  have aux := mul_le_mul_of_nonneg_right (sub_nonneg.mp (gn hr w t a)) (en hr w a y)
  have ub : cor G w a y ≤ eff G w a y := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  exact (sub_nonpos.mpr ub).not_gt ((gp hr w ya.symm).mpr h)

theorem noConf (hr : Rank G r) (ty : t ≠ y) (ta : t ≠ a) (ya : y ≠ a) (tb : t ≠ b)
    (hg : Good G t y a b) (no : ¬ Path (bar G {a}) t y)
    (back : ¬ Fork (under G {t}) t y) :
    DSep G {t} {y} {a} := by
  let w := base n
  have sub : (under (under G {a}) {t}).Sub (under G {t}) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  have hu := hr.sub (subU G a)
  have away : ¬ Fork (under G {a}) t y := by
    intro f
    have g := gapZero hu w ty (fun h => back (h.sub sub))
    have p := (cp hu w).mpr f
    unfold gap at g
    exact no (((ep hu w).mp (by linarith)).keep ya)
  by_cases f : Fork G t a
  · apply DSep.symm
    exact sep1 ya ta (fun h => away h.sym) (fun h => noArm hr ty ta ya tb hg no back f h.sym)
  · exact sep1 ta ya away (fun h => f (h.sub (subU G a)))

/- To deal with a back-door connection between T and Y, first cut all edges
out of T. We can then vary the incoming weights at T without changing the
correlations among the remaining variables. -/
def cut (w : Wt n) (i : Fin n) (S : Finset (Fin n)) : Wt n where
  f k l := if k = i ∧ l ∈ S then w.f k l / 2 else w.f k l
  pos k l := by split <;> linarith [w.pos k l]
  bd k l := by split <;> linarith [w.pos k l,w.bd k l]

theorem unchanged (hr : Rank G r) (w : Wt n) (i : Fin n) (S : Finset (Fin n))
    (j k : Fin n) (ji : j ≠ i) (ki : k ≠ i) (lj : r j ≤ r i) (lk : r k ≤ r i) :
    cor G (cut w i S) j k = cor G w j k := by
  revert ji ki lj lk
  apply pairInd r _ _ _ _ j k
  · intro l _ _ _ _
    rw [diag hr,diag hr]
  · intro u v h nv nu lv lu
    rw [csym,csym G w,h nu nv lu lv]
  · intro u v ne le ih nu nv lu lv
    rw [crec hr _ ne le,crec hr _ ne le]
    refine sum_congr rfl fun l hl => ?_
    have lt := lt_of_lt_of_le (hr u l hl) lu
    have nl : l ≠ i := by rintro rfl; omega
    rw [ih l (hr u l hl) nl nv lt.le lv]
    simp [cut,nu]

theorem cutSum (hr : Rank G r) (w : Wt n) (S : Finset (Fin n))
    (ne : i ≠ j) (le : r j ≤ r i) :
    cor G (cut w i S) i j = ∑ l ∈ G i,
      (if l ∈ S then w.f i l / 2 else w.f i l) * cor G w l j := by
  rw [crec hr _ ne le]
  refine sum_congr rfl fun l hl => ?_
  have lt := hr _ _ hl
  have nl : l ≠ i := by rintro rfl; omega
  rw [unchanged hr w i S l j nl ne.symm lt.le le]
  simp [cut]

theorem halve (hr : Rank G r) (w : Wt n) (ne : i ≠ j) (le : r j ≤ r i) :
    cor G (cut w i univ) i j = cor G w i j / 2 := by
  rw [cutSum hr w _ ne le,crec hr w ne le,sum_div]
  exact sum_congr rfl fun l _ => by simp; ring

theorem cutOne (hr : Rank G r) (w : Wt n) (ne : i ≠ j) (le : r j ≤ r i) (e : k ∈ G i) :
    cor G w i j - cor G (cut w i {k}) i j = w.f i k / 2 * cor G w k j := by
  rw [cutSum hr w _ ne le,crec hr w ne le,← sum_sub_distrib,sum_eq_single_of_mem k e]
  · simp; ring
  · intro l _ nl; simp [nl]

theorem distinguishHigh (hr : Rank G r) (ab : a ≠ b) (ia : i ≠ a)
    (li : r i ≤ r a) (lb : r b ≤ r a)
    (eq : ∀ w : Wt n, cor G w i a = cor G w i b) (h : Fork G i a) : False := by
  let w := base n
  have q := eq (cut w a univ)
  rw [unchanged hr w a univ i b ia ab.symm li lb,csym,halve hr w ia.symm li,
    csym G w a i] at q
  linarith [(cp hr w).mpr h,eq w]

/-- Universal equality of two correlations with distinct endpoints forces
both to vanish. If i is latest, halving a single incoming weight propagates
the equality to the corresponding parent. Otherwise halve the entire row
of the latest endpoint. -/
theorem distinguish (hr : Rank G r) (ab : a ≠ b)
    (eq : ∀ w : Wt n, cor G w i a = cor G w i b) : ¬ Fork G i a := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    intro f
    have ia : i ≠ a := by
      intro e; subst i
      have g := eq (base n)
      rw [diag hr] at g
      linarith [cbound hr (base n) ab]
    have ib : i ≠ b := by
      intro e; subst i
      have g := eq (base n)
      rw [diag hr] at g
      linarith [cbound hr (base n) ab.symm]
    by_cases la : r a ≤ r i ∧ r b ≤ r i
    · obtain ⟨k,hk,fk⟩ := (forkStep hr ia la.1).mp f
      refine ih k (hr i k hk) (fun w => ?_) fk
      apply mul_left_cancel₀ (show w.f i k / 2 ≠ 0 by linarith [w.pos i k])
      rw [← cutOne hr w ia la.1 hk,← cutOne hr w ib la.2 hk, eq w,eq (cut w i {k})]
    · rcases le_total (r b) (r a) with le|le
      · exact distinguishHigh hr ab ia (by omega) le eq f
      · refine distinguishHigh hr ab.symm ib (by omega) le (fun w => (eq w).symm) ?_
        apply (cp hr (base n)).mp
        rw [← eq]
        exact (cp hr _).mpr f

/-- For a sink T, testing the identity at two scales of its incoming weights
separates the linear and cubic terms. When T and Y share an ancestor this
forces the two correlations with A and B to agree. -/
theorem sinkEq (hr : Rank G r) (ht : ∀ j, r j ≤ r t)
    (ta : t ≠ a) (ty : t ≠ y) (tb : t ≠ b)
    (hg : Good G t y a b) (h : Fork G t y) (w : Wt n) :
    cor G w t a = cor G w t b := by
  have h1 := hg w
  have h2 := hg (cut w t univ)
  rw [early hr _ ty.symm (ht y)] at h1 h2
  rw [halve hr w tb (ht b),halve hr w ta (ht a),halve hr w ty (ht y),
    unchanged hr w t univ a y ta.symm ty.symm (ht a) (ht y)] at h2
  have e : (cor G w t a - cor G w t b) * (cor G w t a + cor G w t b) *
      cor G w t y = 0 := by
    have ez : cor G w t a * cor G w a y = 0 := by linarith only [h1,h2]
    have ez' := congrArg (fun z => cor G w t b ^ 2 * z) ez
    linarith only [ez,ez',h1]
  have z := (mul_eq_zero.mp e).resolve_right ((cp hr w).mpr h).ne'
  rcases mul_eq_zero.mp z with g|g
  · exact sub_eq_zero.mp g
  · linarith [cn hr w t a,cn hr w t b]

theorem sink (hr : Rank G r) (ta : t ≠ a) (ty : t ≠ y) (tb : t ≠ b) (ab : a ≠ b)
    (hg : Good (under G {t}) t y a b) (h : Fork (under G {t}) t y) :
    ¬ Fork (under G {t}) t a := by
  let R := fun i => if i = t then (∑ j, r j) + 1 else r i
  have ht : ∀ j, R j ≤ R t := by
    intro j
    have le : r j ≤ ∑ k, r k := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [R,ite_true]
    split <;> omega
  have hR : Rank (under G {t}) R := by
    intro i j hj
    obtain ⟨e,ne⟩ := mem_sdiff.mp hj
    have ni : j ≠ t := by simpa using ne
    have lt := hr i j e
    have le : r j ≤ ∑ k, r k := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)
    simp only [R, ni, ↓reduceIte]
    split <;> omega
  exact distinguish hR ab (sinkEq hR ht ta ty tb hg h)

/-- In the full graph, the lower bound on the A-Y correlation forces the
T-B correlation to vanish whenever the T-Y excess is positive. -/
theorem noTB (hr : Rank G r) (ta : t ≠ a) (ty : t ≠ y) (tb : t ≠ b)
    (hg : Good G t y a b) (no : ¬ Path (bar G {a}) t y)
    (h : Fork (under G {t}) t y) (free : ¬ Fork (under G {t}) t a) :
    ¬ Fork G t b := by
  intro f
  let w := base n
  have z := gapZero hr w ta free
  have za := sub_eq_zero.mp z
  have p := (gp hr w ty).mpr h
  have q := (cp hr w).mpr f
  have lo := wLower hr w t a y z
  rw [← za] at lo
  have up := through hr w ta no
  rw [← za] at up
  have le : cor G w t y - cor G w t a * cor G w a y ≤
      (1 - cor G w t a ^ 2) * gap G w t y := by
    have g : gap G w t y = cor G w t y - eff G w t y := rfl
    linarith only [up, g, mul_le_mul_of_nonneg_left lo (cn hr w t a)]
  have eq := hg w
  have le' := mul_le_mul_of_nonneg_left le (csmall hr w tb).le
  rw [eq] at le'
  have pos := mul_pos (mul_pos q q) (mul_pos (csmall hr w ta) p)
  unfold gap at le' pos
  linarith only [le',pos]

/-- Apply the unconfounded case after cutting incoming edges at T.
The resulting exclusion of a common ancestor transfers to paths avoiding T. -/
theorem armSep (hr : Rank G r) (ta : t ≠ a) (ty : t ≠ y) (tb : t ≠ b) (ya : y ≠ a)
    (hg : Good (bar G {t}) t y a b) (no : ¬ Path (bar G {a}) t y)
    (free : ¬ Fork (under G {t}) t a) (f : Fork G t a) :
    DSep (under G {a}) {a} {y} {t} := by
  let w := base n
  have z := gapZero hr w ta free
  have p := (cp hr w).mpr f
  have path : Path G t a := (ep hr w).mp (by unfold gap at z; linarith)
  have sub : (bar (bar G {t}) {a}).Sub (bar G {a}) := by
    intro j
    simp only [bar]
    split_ifs <;> simp
  have arm := noArm (hr.sub (subB G t)) ty ta ya tb hg
    (fun h => no (h.sub sub)) (noBack (by simp [bar]) ty) ⟨t,.refl,path.keepRoot hr⟩
  have sub1 : (bar (under G {a}) {t}).Sub (under (bar G {t}) {a}) := by
    intro j
    simp only [bar,under]
    split <;> simp
  have sub2 : (under (under G {a}) {t}).Sub (under G {t}) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  apply sep1 ta.symm ty.symm
  · rintro ⟨k,p1,p2⟩
    exact arm ⟨k,(p1.keep ta.symm).sub sub1,(p2.keep ty.symm).sub sub1⟩
  · exact fun h => free (h.sym.sub sub2)

theorem necessary : Formula.Necessary F C := by
  intro n G hG R inj hv
  obtain ⟨r,hr⟩ := hG
  change Rank G r at hr
  let t := R 0
  let y := R 1
  let a := R 2
  let b := R 3
  have ty : t ≠ y := inj.ne (by decide)
  have ta : t ≠ a := inj.ne (by decide)
  have tb : t ≠ b := inj.ne (by decide)
  have ya : y ≠ a := inj.ne (by decide)
  have ab : a ≠ b := inj.ne (by decide)
  have all : ∀ H, Graph.Sub H G → Good H t y a b :=
    fun H sub => ident (hr.sub sub) R inj
      (fun c => Formula.Valid.anti sub (hv c))
  have main := all G (fun _ => Subset.rfl)
  have no : ¬ Path (bar G {a}) t y :=
    noDirect hr ta ty tb (all _ (fun i => (subB (bar G {a}) t i).trans (subB G a i)))
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    LawfulSingleton.insert_empty_eq]
  by_cases h : Fork (under G {t}) t y
  · have free := sink hr ta ty tb ab (all _ (subU G t)) h
    refine Or.inr ⟨sep0 (noTB hr ta ty tb main no h free), ?_, ?_⟩
    · intro anc
      obtain ⟨v,hv',p⟩ := pAnc anc
      rw [mem_singleton.mp hv'] at p
      exact no p
    · by_cases f : Fork G t a
      · exact Or.inr ⟨sep0 free,armSep hr ta ty tb ya (all _ (subB G t)) no free f⟩
      · exact Or.inl (sep0 f)
  · exact Or.inl ⟨noConf hr ty ta ya tb main no h, sep0 h⟩

end


end IdTheory.Discovered.Shape46

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.C :=
  IdTheory.Discovered.Shape46.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape46.necessary

#print axioms IdTheory.Discovered.Shape46.necessary
