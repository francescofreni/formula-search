import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape45

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B]))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({B} ⊥ {Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))))))
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/-!
# Necessity for shape 45

Use the universal validity hypothesis only on binary variables with values
encoded by signs. The key consequence is the moment equation in `Test`.
Linear conditional means make this a polynomial identity in edge weights.
When T and B have no common ancestor, that identity loses information.
In that case a single quadratic term at a collider supplies the missing test.

## Graph facts

A walk follows directed edges. A fork consists of two walks with the same
source. To prove separation, partition the ancestral graph into two sets
closed under parents after removing the outgoing edges of the conditioning
set. The color of a vertex is then preserved by moral adjacency off that set.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

inductive Walk (G : Graph I) (x : I) : I → Prop
  | refl : Walk G x x
  | step {y z : I} : Walk G x y → y ∈ G z → Walk G x z

def Fork (G : Graph I) (x y : I) := ∃ w, Walk G w x ∧ Walk G w y

omit [Fintype I] [DecidableEq I] in
lemma Walk.trans {w : I} (h : Walk G w x) (k : Walk G x y) : Walk G w y := by
  induction k with
  | refl => exact h
  | step _ e ih => exact ih.step e

omit [Fintype I] [DecidableEq I] in
lemma Walk.edge (h : x ∈ G y) : Walk G x y := Walk.refl.step h

omit [Fintype I] [DecidableEq I] in
lemma Walk.sub {H : Graph I} (s : H.Sub G) (h : Walk H x y) : Walk G x y := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact ih.step (s _ e)

def Ranked (G : Graph I) (r : I → ℕ) := ∀ i, ∀ j ∈ G i, r j < r i

omit [Fintype I] in
lemma Walk.lt {r : I → ℕ} (R : Ranked G r) (h : Walk G x y) (d : x ≠ y) :
    r x < r y := by
  induction h with
  | refl => exact (d rfl).elim
  | @step i j _ e ih =>
    by_cases p : x = i
    · subst i; exact R _ _ e
    exact lt_trans (ih p) (R _ _ e)

omit [Fintype I] [DecidableEq I] in
lemma Walk.last (h : Walk G x y) (d : x ≠ y) : ∃ i ∈ G y, Walk G x i := by
  cases h with
  | refl => exact (d rfl).elim
  | step h e => exact ⟨_,e,h⟩

omit [Fintype I] [DecidableEq I] in
lemma Fork.sym (h : Fork G x y) : Fork G y x := by
  obtain ⟨w,u,v⟩ := h
  exact ⟨w,v,u⟩

omit [Fintype I] [DecidableEq I] in
lemma Fork.extend (h : Fork G x y) (e : y ∈ G z) : Fork G x z := by
  obtain ⟨w,u,v⟩ := h
  exact ⟨w,u,v.step e⟩

omit [Fintype I] in
lemma Fork.last {r : I → ℕ} (R : Ranked G r) (d : x ≠ y) (l : r x ≤ r y)
    (h : Fork G x y) : ∃ i ∈ G y, Fork G x i := by
  obtain ⟨w,u,v⟩ := h
  obtain ⟨i,e,k⟩ := v.last (by
    rintro rfl
    exact (not_lt_of_ge l) (u.lt R d.symm))
  exact ⟨i,e,w,u,k⟩

lemma ancWalk {S : Finset I} (h : x ∈ ancestors G S) : ∃ i ∈ S, Walk G x i := by
  unfold ancestors at h
  generalize Fintype.card I = n at h
  induction n generalizing x with
  | zero => exact ⟨_,h,.refl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    rcases mem_union.mp h with k | k
    · exact ih k
    obtain ⟨_,i,hi,e⟩ := mem_filter.mp k
    obtain ⟨j,hj,p⟩ := ih hi
    exact ⟨j,hj,(Walk.edge e).trans p⟩

lemma ancOne (h : x ∈ ancestors G {y}) : Walk G x y := by
  obtain ⟨i,hi,p⟩ := ancWalk h
  rwa [mem_singleton.mp hi] at p

lemma sepColor {Z : Finset I} (L : I → Prop) (hx : L x) (hy : ¬ L y)
    (hp : ∀ i ∈ ancestors G ({x} ∪ {y} ∪ Z), ∀ j ∈ G i, j ∉ Z → (L j ↔ L i)) :
    DSepDir G {x} {y} Z := by
  apply disjoint_left.mpr
  intro w hw wy
  apply hy
  rw [← mem_singleton.mp (mem_sdiff.mp wy).1]
  clear wy
  suffices L w ∧ w ∉ Z from this.1
  generalize Fintype.card I = n at hw
  induction n generalizing w with
  | zero => exact ⟨(mem_singleton.mp (mem_sdiff.mp hw).1).symm ▸ hx, (mem_sdiff.mp hw).2⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hw
    rcases mem_union.mp hw with h | h
    · exact ih h
    obtain ⟨_,nw,i,hi,ai,aw,e⟩ := mem_filter.mp h
    obtain ⟨li,ni⟩ := ih hi
    refine ⟨?_,nw⟩
    rcases e with e|e|⟨j,hj,e,f⟩
    · exact (hp i ai w e nw).mpr li
    · exact (hp w aw i e ni).mp li
    exact (hp j hj w f nw).mpr ((hp j hj i e ni).mp li)

lemma sepSets {Z : Finset I} (L R : I → Prop) (hx : L x) (hy : R y)
    (hz : ∀ i ∈ Z, L i ∨ R i)
    (dl : ∀ i j, j ∈ under G Z i → L i → L j)
    (dr : ∀ i j, j ∈ under G Z i → R i → R j)
    (dis : ∀ i, L i → R i → False) : DSep G {x} {y} Z := by
  have cl : ∀ i ∈ ancestors G ({x} ∪ {y} ∪ Z), ∀ j ∈ G i, j ∉ Z → (L j ↔ L i) := by
    intro i hi j e n
    have u : j ∈ under G Z i := mem_sdiff.mpr ⟨e,n⟩
    refine ⟨fun lj => ?_,dl i j u⟩
    suffices L i ∨ R i from this.resolve_right fun f => dis _ lj (dr i j u f)
    obtain ⟨v,hv,p⟩ := ancWalk hi
    have hv' : L v ∨ R v := by
      simp only [mem_union, mem_singleton] at hv
      rcases hv with (rfl|rfl)|h
      · exact .inl hx
      · exact .inr hy
      exact hz _ h
    clear hi e n u lj hv
    induction p with
    | refl => exact hv'
    | @step k m _ f ih =>
      apply ih
      by_cases q : k ∈ Z
      · exact hz _ q
      have h := mem_sdiff.mpr ⟨f,q⟩
      exact hv'.imp (dl _ _ h) (dr _ _ h)
  refine ⟨sepColor L hx (fun h => dis _ h hy) cl,
    sepColor (fun i => ¬ L i) (fun h => dis _ h hy) (not_not.mpr hx) ?_⟩
  intro i hi j e n
  rw [union_comm ({y} : Finset I)] at hi
  exact not_congr (cl i hi j e n)

lemma sep0 (h : ¬Fork G x y) : DSep G {x} {y} ∅ := by
  refine sepSets (fun i => Walk G i x) (fun i => Walk G i y) .refl .refl
    (by simp) ?_ ?_ (fun i u v => h ⟨i,u,v⟩)
  all_goals
    intro i j e p
    rw [under_empty] at e
    exact (Walk.edge e).trans p

abbrev cut (G : Graph I) (z : I) := under G {z}

lemma sep1aux (h : ¬Fork (cut G z) x y) (k : ¬Fork (cut G z) x z) :
    DSep G {x} {y} {z} := by
  refine sepSets (fun i => Walk (cut G z) i x)
    (fun i => Walk (cut G z) i y ∨ Walk (cut G z) i z) .refl (.inl .refl)
    ?_ (fun _ _ e p => (Walk.edge e).trans p)
    (fun _ _ e p => p.imp ((Walk.edge e).trans) ((Walk.edge e).trans)) ?_
  · intro i hi
    rw [mem_singleton.mp hi]
    exact .inr (.inr .refl)
  intro i u v
  exact v.elim (fun w => h ⟨i,u,w⟩) (fun w => k ⟨i,u,w⟩)

lemma sep1 (h : ¬Fork (cut G z) x y)
    (k : ¬Fork (cut G z) x z ∨ ¬Fork (cut G z) y z) : DSep G {x} {y} {z} :=
  k.elim (sep1aux h) (fun f => (sep1aux (fun p => h p.sym) f).symm)

omit [Fintype I] in
lemma cutSub (G : Graph I) (z : I) : (cut G z).Sub G := fun _ _ h => (mem_sdiff.mp h).1
omit [Fintype I] in
lemma cutRank {r : I → ℕ} (R : Ranked G r) (z : I) : Ranked (cut G z) r :=
  fun i j h => R i j (cutSub G z i h)

end

/-!
## Binary tables and elimination

The kernel f gives the conditional mean of the sign. The product law and
its moments are finite sums, defined even for signed tables. The peeling
lemma integrates one maximal vertex. Its regression consequence replaces
that vertex's sign by its conditional mean inside a moment.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

abbrev Bit := Fin 2
abbrev Obs (I : Type) := I → Bit
abbrev K (I : Type) := I → Obs I → ℝ

def sg (u : Bit) : ℝ := if u = 0 then 1 else -1
lemma sq (u : Bit) : sg u * sg u = 1 := by unfold sg; split <;> norm_num
lemma sq2 (u : Bit) : sg u ^ 2 = 1 := by rw [pow_two,sq]

def Loc (G : Graph I) (f : K I) : Prop :=
  ∀ i u v, (∀ j ∈ G i, u j = v j) → f i u = f i v

def tab (f : K I) (i : I) (u : Obs I) (v : Bit) := (1 + sg v * f i u) / 2
def law (f : K I) (u : Obs I) := ∏ i, tab f i u (u i)
def E (P : Obs I → ℝ) (g : Obs I → ℝ) := ∑ u, P u * g u
def mean (f : K I) (i : I) := E (law f) fun u => sg (u i)
def co (f : K I) (i j : I) := E (law f) fun u => sg (u i) * sg (u j)
def tri (f : K I) (i j k : I) := E (law f) fun u => sg (u i) * sg (u j) * sg (u k)

lemma Esum (P : Obs I → ℝ) (S : Finset I) (g : I → Obs I → ℝ) :
    (E P fun u => ∑ j ∈ S, g j u) = ∑ j ∈ S, E P (g j) := by
  simp only [E, mul_sum]
  rw [sum_comm]

lemma Escale (P : Obs I → ℝ) (c : ℝ) (g : Obs I → ℝ) :
    (E P fun u => c * g u) = c * E P g := by
  simp only [E, mul_sum, mul_left_comm]

lemma avg (g : Obs I → ℝ) (i : I) :
    ∑ u, g u = ∑ u, (g (Function.update u i 0) + g (Function.update u i 1)) / 2 := by
  let e := Equiv.piSplitAt i (fun _ : I => Bit)
  rw [← Equiv.sum_comp e.symm g, ← Equiv.sum_comp e.symm
    (fun u => (g (Function.update u i 0) + g (Function.update u i 1)) / 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  have d (k l : Bit) : Function.update (e.symm (k,u)) i l = e.symm (l,u) := by
    apply e.injective
    rw [Equiv.apply_symm_apply]
    rw [show e = Equiv.piSplitAt i (fun _ : I => Bit) from rfl, Equiv.piSplitAt_apply]
    have hh := e.apply_symm_apply (k,u)
    rw [Function.update_self]
    congr 1
    funext j
    rw [Function.update_of_ne j.property]
    exact congrFun (congrArg Prod.snd hh) j
  simp only [d]
  ring

def part (f : K I) (S : Finset I) (u : Obs I) :=
  ∏ j, if j ∈ S then tab f j u (u j) else (1:ℝ)/2

variable {r : I → ℕ} {f : K I}
lemma peel (R : Ranked G r) (L : Loc G f) {S : Finset I} {i : I} (hi : i ∈ S)
    (hm : ∀ j ∈ S, r j ≤ r i) (g : Obs I → ℝ)
    (hg : ∀ u k, g (Function.update u i k) = g u) (p : Bit → ℝ) :
    (E (part f S) fun u => g u * p (u i)) =
    E (part f (S.erase i)) fun u => g u * (tab f i u 0 * p 0 + tab f i u 1 * p 1) := by
  unfold E
  rw [avg _ i]
  apply sum_congr rfl
  intro u _
  let d := ∏ j ∈ univ.erase i, if j ∈ S then tab f j u (u j) else (1:ℝ)/2
  have h (j : I) (hj : j ∈ S) (k : Bit) : f j (Function.update u i k) = f j u := by
    apply L
    intro m e
    exact Function.update_of_ne (fun he => by subst m; exact (not_lt_of_ge (hm j hj)) (R j _ e)) _ _
  have b1 (k : Bit) : part f S (Function.update u i k) = d * tab f i u k := by
    unfold part
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [ite_eq_left hi, Function.update_self, tab, h i hi]
    congr 1
    apply prod_congr rfl
    intro j hj
    by_cases v : j ∈ S
    · simp [v,tab,h j v,Function.update_of_ne (mem_erase.mp hj).1]
    simp [v]
  have b2 : part f (S.erase i) u = d * (1/2) := by
    unfold part
    rw [← prod_erase_mul _ _ (mem_univ i)]
    simp only [notMem_erase, ite_false]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [(mem_erase.mp hj).1]
  simp only [b1,b2,hg,Function.update_self]
  ring

lemma peel0 (R : Ranked G r) (L : Loc G f) {S : Finset I} {i : I} (hi : i ∈ S)
    (hm : ∀ j ∈ S, r j ≤ r i) (g : Obs I → ℝ)
    (hg : ∀ u k, g (Function.update u i k) = g u) :
    E (part f S) g = E (part f (S.erase i)) g := by
  have h := peel R L hi hm g hg (fun _ => 1)
  have d (u : Obs I) : tab f i u 0 + tab f i u 1 = 1 := by
    norm_num [tab,sg]; ring
  simpa only [mul_one,d] using h

lemma total (R : Ranked G r) (L : Loc G f) : ∑ u, law f u = 1 := by
  suffices ∀ S, E (part f S) (fun _ => 1) = 1 by
    simpa [part,law,E] using this univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with h|h
    · subst S
      simp [E,part,Bit]
    obtain ⟨i,hi,hm⟩ := exists_max_image S r h
    rw [peel0 R L hi (fun j hj => hm j hj) _ (by intros; rfl)]
    exact ih _ (erase_ssubset hi)

lemma regress (R : Ranked G r) (L : Loc G f) (i : I) (g : Obs I → ℝ)
    (hg : ∀ j, r i ≤ r j → ∀ u k, g (Function.update u j k) = g u) :
    (E (law f) fun u => g u * sg (u i)) = E (law f) fun u => g u * f i u := by
  suffices ∀ S : Finset I, i ∈ S →
      (E (part f S) fun u => g u * sg (u i)) = E (part f S) fun u => g u * f i u by
    have h : part f univ = law f := by funext u; simp [part,law]
    simpa only [h] using this univ (mem_univ i)
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hi
    have aux (j : I) (hj : r i ≤ r j) (u : Obs I) (k : Bit) :
        g (Function.update u j k) * f i (Function.update u j k) = g u * f i u := by
      rw [hg j hj]
      congr 1
      apply L
      intro m e
      exact Function.update_of_ne (fun he => by subst m; exact (not_lt_of_ge hj) (R i _ e)) _ _
    by_cases hm : ∀ j ∈ S, r j ≤ r i
    · rw [peel R L hi hm g (hg _ le_rfl) sg,
        peel0 R L hi hm _ (aux _ le_rfl)]
      have d (u : Obs I) : tab f i u 0 * sg 0 + tab f i u 1 * sg 1 = f i u := by
        norm_num [tab,sg]; ring
      simp only [d]
    obtain ⟨j,hj,mj⟩ := exists_max_image S r ⟨i,hi⟩
    have ne : i ≠ j := by rintro rfl; exact hm mj
    have le := mj _ hi
    rw [peel0 R L hj mj (fun u => g u * sg (u i)) (by
      intro u k; rw [hg _ le, Function.update_of_ne ne]),
      peel0 R L hj mj _ (aux _ le)]
    exact ih _ (erase_ssubset hj) (mem_erase.mpr ⟨ne,hi⟩)

lemma coSym (f : K I) (i j : I) : co f i j = co f j i := by
  unfold co
  simp only [mul_comm]

lemma coSelf (R : Ranked G r) (L : Loc G f) (i : I) : co f i i = 1 := by
  simp only [co,E,sq,mul_one,total R L]

end

/-!
## Linear conditional means

Here c is the observational pair moment and p is the mean after setting
one sign to +1. Their recursions detect forks and directed walks. The
weight 2 will only be used to evaluate polynomial identities.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

def force (f : K I) (t : I) : K I := fun i u => if i = t then 1 else f i u
omit [Fintype I] in
lemma Loc.forceL (L : Loc G f) (t : I) : Loc G (force f t) := by
  intro i u v h
  simp [force,L i u v h]

abbrev W (I : Type) := I → I → ℝ
def lin (G : Graph I) (w : W I) : K I := fun i u => ∑ j ∈ G i, w i j * sg (u j)
def c (G : Graph I) (w : W I) := co (lin G w)
def p (G : Graph I) (w : W I) (i : I) := mean (force (lin G w) i)

omit [Fintype I] [DecidableEq I] in
lemma linL (G : Graph I) (w : W I) : Loc G (lin G w) := by
  intro i u v h
  apply sum_congr rfl
  intro j hj
  rw [h j hj]

variable (R : Ranked G r) (J : Function.Injective r) (w : W I)
lemma cs (G : Graph I) (w : W I) (i j : I) : c G w i j = c G w j i := coSym _ _ _

include R
lemma reg1 (L : Loc G f) (i : I) : mean f i = E (law f) (f i) := by
  simpa [mean] using regress R L i (fun _ => 1) (by intros; rfl)

lemma reg2 (L : Loc G f) (h : r x < r y) :
    co f x y = E (law f) fun u => sg (u x) * f y u := by
  apply regress R L
  intro j hj u k
  rw [Function.update_of_ne (show x ≠ j by rintro rfl; omega)]

lemma cdiag (i : I) : c G w i i = 1 := coSelf R (linL G w) i

lemma cstep (h : r x < r y) : c G w x y = ∑ j ∈ G y, w y j * c G w x j := by
  rw [c,reg2 R (linL G w) h]
  simp only [lin,E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold co E
  rw [mul_sum]
  apply sum_congr rfl
  intros
  ring

lemma linMean (i : I) : mean (lin G w) i = 0 := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    rw [reg1 R (linL G w)]
    change (E _ fun u => ∑ j ∈ G i, w i j * sg (u j)) = 0
    rw [Esum]
    apply sum_eq_zero
    intro j e
    rw [Escale,show E (law (lin G w)) (fun u => sg (u j)) = 0 from ih j (R i j e),mul_zero]

lemma psame (i : I) : p G w i i = 1 := by
  unfold p
  rw [reg1 R ((linL G w).forceL i)]
  simp only [E,force,ite_true,mul_one]
  exact total R ((linL G w).forceL i)

lemma pstep (h : y ≠ x) : p G w x y = ∑ j ∈ G y, w y j * p G w x j := by
  unfold p
  rw [reg1 R ((linL G w).forceL x)]
  have hh : force (lin G w) x y = lin G w y := by funext; simp [force,h]
  rw [hh]
  change (E _ fun u => ∑ j ∈ G y, w y j * sg (u j)) = _
  rw [Esum]
  apply sum_congr rfl
  intro j _
  exact Escale _ _ _

lemma pzero (n : ¬Walk G x y) : p G w x y = 0 := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    rw [pstep R w (show y ≠ x by rintro rfl; exact n .refl)]
    apply sum_eq_zero
    intro j hj
    rw [ih j (R y j hj) (fun q => n (q.step hj)),mul_zero]

omit R [Fintype I] [DecidableEq I] in
lemma pairInd {P : I → I → Prop} (J' : Function.Injective r)
    (diag : ∀ i, P i i) (sym : ∀ i j, P i j → P j i)
    (st : ∀ i j, r i < r j → (∀ k, r k < r j → P i k) → P i j) :
    ∀ i j, P i j := by
  suffices ∀ n i j, r i + r j < n → P i j by
    exact fun i j => this _ i j (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i j l
    rcases lt_trichotomy (r i) (r j) with h|h|h
    · exact st i j h (fun k hk => ih _ _ (by omega))
    · rw [J' h]; exact diag _
    exact sym _ _ (st _ _ h (fun k hk => sym _ _ (ih k j (by omega))))

include J in
lemma czero (n : ¬Fork G x y) : c G w x y = 0 := by
  revert n
  refine pairInd (P := fun i j => ¬Fork G i j → c G w i j = 0) J ?_ ?_ ?_ x y
  · exact fun i h => (h ⟨i,.refl,.refl⟩).elim
  · intro i j h n
    rw [cs]
    exact h (fun f => n f.sym)
  intro i j l ih n
  rw [cstep R w l]
  apply sum_eq_zero
  intro k e
  rw [ih k (R j k e) (fun h => n (h.extend e)),mul_zero]

def twoW : W I := fun _ _ => 2

lemma ppos (h : Walk G x y) : 1 ≤ p G twoW x y := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    by_cases d : y = x
    · subst y; rw [psame R]
    have nn (j : I) (e : j ∈ G y) : 0 ≤ p G twoW x j := by
      by_cases f : Walk G x j
      · exact le_trans zero_le_one (ih j (R y j e) f)
      rw [pzero R _ f]
    obtain ⟨j,e,k⟩ := h.last (Ne.symm d)
    rw [pstep R _ d]
    exact le_trans (show 1 ≤ twoW y j * p G twoW x j by
      change 1 ≤ 2 * p G twoW x j; linarith [ih j (R y j e) k])
      (single_le_sum (f := fun i => twoW y i * p G twoW x i)
        (fun i hi => mul_nonneg (by norm_num [twoW]) (nn i hi)) e)

include J in
lemma cpos (h : Fork G x y) : 1 ≤ c G twoW x y := by
  revert h
  refine pairInd (P := fun i j => Fork G i j → 1 ≤ c G twoW i j) J ?_ ?_ ?_ x y
  · intro i _; rw [cdiag R]
  · intro i j h n; rw [cs]; exact h n.sym
  intro i j l ih n
  have nn (k : I) (e : k ∈ G j) : 0 ≤ c G twoW i k := by
    by_cases f : Fork G i k
    · exact le_trans zero_le_one (ih k (R j k e) f)
    rw [czero R J _ f]
  obtain ⟨k,e,h⟩ := n.last R (by rintro rfl; omega) l.le
  rw [cstep R _ l]
  exact le_trans (show 1 ≤ twoW j k * c G twoW i k by
    change 1 ≤ 2 * c G twoW i k; linarith [ih k (R j k e) h])
    (single_le_sum (f := fun m => twoW j m * c G twoW i m)
      (fun m hm => mul_nonneg (by norm_num [twoW]) (nn m hm)) e)

include J in
lemma cnon : 0 ≤ c G twoW x y := by
  by_cases h : Fork G x y
  · exact le_trans zero_le_one (cpos R J h)
  rw [czero R J _ h]

include J in
lemma noF (h : c G twoW x y = 0) : ¬Fork G x y := fun e => by
  linarith [cpos R J e]

lemma noP (h : p G twoW x y = 0) : ¬Walk G x y := fun e => by
  linarith [ppos R e]

end

/-!
## Removing edges

Setting weights incident to z to zero isolates it. For the other endpoints
this leaves the pair moment in the graph with outgoing edges of z cut.
The residual calculation below separates the contribution through z
when at least one endpoint is outside its descendants.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

variable (R : Ranked G r) (J : Function.Injective r) (w : W I)
def iso (z : I) (w : W I) : W I := fun i j => if i = z ∨ j = z then 0 else w i j

omit [Fintype I] in
lemma sumCut (G : Graph I) (i z : I) (g : I → ℝ) (h : g z = 0) :
    ∑ j ∈ G i, g j = ∑ j ∈ cut G z i, g j := by
  symm
  apply sum_subset (cutSub G z i)
  intro j hj nj
  by_cases d : j = z
  · rwa [d]
  exact (nj (mem_sdiff.mpr ⟨hj,by simpa using d⟩)).elim

include R J
lemma isoC (d : x ≠ z) (e : y ≠ z) :
    c G (iso z w) x y = c (cut G z) w x y := by
  revert d e
  refine pairInd (P := fun x y => x ≠ z → y ≠ z →
    c G (iso z w) x y = c (cut G z) w x y) J ?_ ?_ ?_ x y
  · intros; rw [cdiag R,cdiag (cutRank R z)]
  · intro i j h u v; rw [cs,cs (cut G z),h v u]
  intro i j l ih u v
  rw [cstep R _ l,cstep (cutRank R z) _ l,sumCut G j z _ (by simp [iso])]
  apply sum_congr rfl
  intro k hk
  have n := (mem_sdiff.mp hk).2
  rw [mem_singleton] at n
  rw [ih _ (R j k (cutSub _ _ _ hk)) u n]
  simp [iso,v,n]

lemma isoZ (d : y ≠ z) : c G (iso z w) z y = 0 := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    rcases lt_or_gt_of_ne (J.ne d) with h|h
    · rw [cs,cstep R _ h]
      simp [iso]
    rw [cstep R _ h]
    apply sum_eq_zero
    intro k e
    by_cases n : k = z
    · simp [iso,n]
    rw [ih _ (R y k e) n,mul_zero]

omit J in
lemma isoP (e : y ≠ z) : p G (iso z w) x y = p (cut G z) w x y := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    by_cases n : y = x
    · subst y; rw [psame R,psame (cutRank R z)]
    rw [pstep R _ n,pstep (cutRank R z) _ n,sumCut G y z _ (by simp [iso])]
    apply sum_congr rfl
    intro k hk
    have q := (mem_sdiff.mp hk).2
    rw [mem_singleton] at q
    rw [ih _ (R y k (cutSub _ _ _ hk)) q]
    simp [iso,e,q]

lemma before (hx : r x ≤ r z) (hy : r y ≤ r z) :
    c G w x y = c (cut G z) w x y := by
  revert hx hy
  refine pairInd (P := fun x y => r x ≤ r z → r y ≤ r z →
    c G w x y = c (cut G z) w x y) J ?_ ?_ ?_ x y
  · intros; rw [cdiag R,cdiag (cutRank R z)]
  · intro i j h u v; rw [cs,cs (cut G z),h v u]
  intro i j l ih u v
  have h : cut G z j = G j := by
    ext k
    simp only [cut,under,mem_sdiff,mem_singleton,and_iff_left_iff_imp]
    intro e he
    subst k
    exact (not_lt_of_ge v) (R _ _ e)
  rw [cstep R _ l,cstep (cutRank R z) _ l,h]
  apply sum_congr rfl
  intro k e
  rw [ih k (R _ _ e) u (le_trans (R _ _ e).le v)]

lemma decomp (d : y ≠ z) : c G w z y = c (cut G z) w z y + p G w z y := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    rcases lt_or_gt_of_ne (J.ne d) with h|h
    · rw [before R J w le_rfl h.le,pzero R w
        (fun q => (not_lt_of_ge h.le) (q.lt R d.symm)),add_zero]
    rw [cstep R _ h,cstep (cutRank R z) _ h,pstep R w d,← sub_eq_iff_eq_add,
      ← sum_sub_distrib,sumCut G y z _ (by rw [cdiag R,psame R,sub_self])]
    apply sum_congr rfl
    intro k e
    have n := (mem_sdiff.mp e).2
    rw [mem_singleton] at n
    rw [ih k (R _ _ (cutSub _ _ _ e)) n]
    ring

def res (G : Graph I) (w : W I) (z i j : I) :=
  c G w i j - c G w z i * c G w z j

omit J in
lemma resStep (l : r x < r y) (m : r z < r y) :
    res G w z x y = ∑ j ∈ cut G z y, w y j * res G w z x j := by
  unfold res
  rw [cstep R w l,cstep R w m,mul_sum,← sum_sub_distrib,
    sumCut G y z _ (by rw [cdiag R,cs G w x z]; ring)]
  apply sum_congr rfl
  intros
  ring

lemma residual (d : x ≠ z) (e : y ≠ z) (n : x ≠ y) (h : ¬Walk G z x ∨ ¬Walk G z y) :
    res G w z x y = res (cut G z) w z x y := by
  revert d e n h
  refine pairInd (P := fun x y => x ≠ z → y ≠ z → x ≠ y → ¬Walk G z x ∨ ¬Walk G z y →
    res G w z x y = res (cut G z) w z x y) J ?_ ?_ ?_ x y
  · exact fun i _ _ h => (h rfl).elim
  · intro i j h u v n m
    have a := h v u n.symm m.symm
    unfold res at *
    rw [cs G w j i,cs (cut G z) w j i,mul_comm (c G w z j),mul_comm (c (cut G z) w z j)]
    exact a
  intro i j l ih u v n bound
  rcases le_or_gt (r j) (r z) with m|m
  · unfold res
    rw [before R J w (le_trans l.le m) m,before R J w le_rfl (le_trans l.le m),
      before R J w le_rfl m]
  rw [resStep R w l m,resStep (cutRank R z) w l m]
  have eq : cut (cut G z) z = cut G z := by
    funext i; ext; simp [cut,under]
  rw [eq]
  apply sum_congr rfl
  intro k hk
  have q := (mem_sdiff.mp hk).2
  rw [mem_singleton] at q
  by_cases ne : i = k
  · subst k
    have h : ¬Walk G z i := bound.elim id (fun a p => a (p.step (cutSub _ _ _ hk)))
    unfold res
    rw [cdiag R,cdiag (cutRank R z),decomp R J w u,pzero R w h,add_zero]
  rw [ih _ (R _ _ (cutSub _ _ _ hk)) u q ne (bound.imp_right (fun a p => a (p.step (cutSub _ _ _ hk))))]


lemma splitC (h : ¬Walk G z x) (e : y ≠ z) (d : x ≠ y) :
    c G w x y = c (cut G z) w x y + c G w z x * p G w z y := by
  have u : x ≠ z := by rintro rfl; exact h .refl
  have k := residual R J w u e d (.inl h)
  unfold res at k
  rw [decomp R J w u,pzero R w h,add_zero,decomp R J w e] at k
  rw [decomp R J w u,pzero R w h,add_zero]
  linarith

omit J in
lemma splitP (e : y ≠ z) (h : ¬Walk G z x) :
    p G w x y = p (cut G z) w x y + p G w x z * p G w z y := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    by_cases n : y = x
    · subst y; rw [psame R,psame (cutRank R z),pzero R w h]; ring
    rw [pstep R _ n,pstep (cutRank R z) _ n,pstep R w e,mul_sum,← sub_eq_iff_eq_add,
      ← sum_sub_distrib,sumCut G y z _ (by rw [psame R]; ring)]
    apply sum_congr rfl
    intro k hk
    have q := (mem_sdiff.mp hk).2
    rw [mem_singleton] at q
    rw [ih _ (R _ _ (cutSub _ _ _ hk)) q]
    ring

end

/-!
## Cell probabilities

Expanding the indicators of binary assignments gives the one-, two- and
three-variable margins. Strict positivity makes it possible to clear the
denominator in the conditional outcome probability.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

lemma indicator (u v : Bit) :
    1 + sg u * sg v = if u = v then 2 else 0 := by
  have cases2 : ∀ k : Bit, k = 0 ∨ k = 1 := by decide
  rcases cases2 u with rfl|rfl <;> rcases cases2 v with rfl|rfl <;> norm_num [sg]

lemma m1 (f : K I) (x : I) (v : Obs I) :
    2 * marg (law f) {x} v = (∑ u, law f u) + sg (v x) * mean f x := by
  simp only [mean,E,marg,sum_filter, mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [mem_singleton,forall_eq]
  have h := indicator (u x) (v x)
  split <;> rename_i e <;> simp only [e,ite_true,ite_false] at h ⊢
  · rw [mul_left_comm (sg _),sq];ring
  linarith only [congrArg (fun k => law f u * k) h]

lemma m2 (f : K I) (x y : I) (v : Obs I) :
    4 * marg (law f) {x,y} v = (∑ u, law f u) + sg (v x) * mean f x +
      sg (v y) * mean f y + sg (v x) * sg (v y) * co f x y := by
  simp only [mean,co,E,marg,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [mem_insert,mem_singleton,or_imp,forall_and,forall_eq]
  symm
  trans law f u * ((1 + sg (u x) * sg (v x)) * (1 + sg (u y) * sg (v y)))
  · ring
  rw [indicator,indicator]
  split_ifs <;> first | ring1 | simp_all

lemma m3 (f : K I) (x y z : I) (v : Obs I) :
    8 * marg (law f) {z,x,y} v = (∑ u, law f u) + sg (v x) * mean f x +
      sg (v y) * mean f y + sg (v z) * mean f z + sg (v x) * sg (v y) * co f x y +
      sg (v x) * sg (v z) * co f x z + sg (v y) * sg (v z) * co f y z +
      sg (v x) * sg (v y) * sg (v z) * tri f x y z := by
  simp only [mean,co,tri,E,marg,sum_filter,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro u _
  simp only [mem_insert,mem_singleton,or_imp,forall_and,forall_eq]
  symm
  trans law f u * ((1 + sg (u x) * sg (v x)) * (1 + sg (u y) * sg (v y)) *
      (1 + sg (u z) * sg (v z)))
  · ring
  rw [indicator,indicator,indicator]
  split_ifs <;> first | ring1 | simp_all

def nice (f : K I) := ∀ i u v, 0 < tab f i u v

lemma cond1 (N : ∑ u, law f u = 1) (Z : ∀ i, mean f i = 0) (x y : I) (v : Obs I) :
    cond (law f) {x} {y} v = (1 + sg (v x) * sg (v y) * co f x y) / 2 := by
  have h := m1 f y v
  have k := m2 f x y v
  rw [N,Z] at h
  rw [N,Z,Z] at k
  rw [cond,singleton_union,show marg (law f) {y} v = 1/2 by linarith]
  linarith

lemma algebraCell (R S Z M U V d a : ℝ)
    (u : U*U=1) (v : V*V=1) (hd : d ≠ 0) (h : 4*d = 1+U*V*R)
    (k : 8*a = 1+U*V*R + U*S + V*Z + U*V*M) :
    (1-R^2)*(a/d) =
      (1-R^2 + U*(S-R*Z) + V*(Z-R*S) + (U*V-R)*M)/2 := by
  rw [← mul_div_assoc,div_eq_iff hd,show d = (1+U*V*R)/4 by linarith,
    show a = (1+U*V*R + U*S + V*Z + U*V*M)/8 by linarith]
  have uu : U^2 = 1 := by rw [pow_two,u]
  have vv : V^2 = 1 := by rw [pow_two,v]
  ring_nf
  simp only [uu,vv]
  ring

lemma cond2 (N : ∑ u, law f u = 1) (Z : ∀ i, mean f i = 0) (P : nice f)
    (t b y : I) (v : Obs I) (vy : sg (v y) = 1) :
    let R := co f t b
    let S := co f t y
    let Z' := co f b y
    (1-R^2)*cond (law f) {y} {t,b} v =
      (1-R^2 + sg (v t)*(S-R*Z') + sg (v b)*(Z'-R*S) +
        (sg (v t)*sg (v b)-R)*tri f t b y)/2 := by
  have h := m2 f t b v
  have k := m3 f t b y v
  simp only [N,Z,vy,mul_zero,add_zero,mul_one] at h k
  have pos (u : Obs I) : 0 < law f u := prod_pos fun i _ => P i u _
  dsimp only
  rw [cond,singleton_union]
  exact algebraCell _ _ _ _ _ _ _ _ (sq _) (sq _)
    (marg_pos (fun u => (pos u).le) _ (pos v)).ne' h k

def binModel (L : Loc G f) (P : nice f) : Model G (fun _ => Bit) where
  cpt := tab f
  local_ i u v h := by funext x; simp [tab,L _ _ _ h]
  pos := P
  norm i u := by rw [Fin.sum_univ_two]; norm_num [tab,sg]; ring

def zer : Obs I := fun _ => 0
lemma forceLaw (L : Loc G f) (P : nice f) (t : I) :
    (binModel L P).doJoint {t} zer = law (force f t) := by
  funext u
  rw [law,← prod_erase_mul _ _ (mem_univ t)]
  have q : ∏ i ∈ univ.erase t, tab (force f t) i u (u i) =
      ∏ i ∈ univ \ {t}, (binModel L P).cpt i u (u i) := by
    apply prod_congr (by ext; simp)
    intro i hi
    simp [binModel,tab,force,show i ≠ t by simpa using hi]
  rw [q,Model.doJoint]
  by_cases h : u t = 0 <;> norm_num [zer,tab,sg,force,h]

end

/-!
## From validity to a moment equation

Use T = +1 and Y = +1. The inner sum rebinds T. After summing over the
three bits, the pair moments involving A enter only through their product.
The term involving the triple moment will be used in the collider case.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

def Test (G : Graph I) (t b a y : I) :=
  ∀ (f : K I), Loc G f → nice f → (∀ i, mean f i = 0) →
    let R := co f t b
    let K' := co f t a * co f a b
    let S := co f t y
    let Z := co f b y
    (1-R^2) * mean (force f t) y =
      R * (Z-R*S + K'*(S-R*Z)) + (K'-R)*tri f t b y

lemma Test.down {H : Graph I} (h : Test G t b a y) (s : H.Sub G) : Test H t b a y :=
  fun f L => h f (fun i u v e => L i u v fun j hj => e j (s i hj))

lemma bitsum (R P Q D X Y M : ℝ) :
    (∑ v : Bit, ∑ a : Bit, ((1 + sg a * sg v * Q) / 2 *
        ((1 + sg v * 1 * R) / 2 *
          ∑ u : Bit, (1 + sg u * sg a * P) / 2 *
            ((D + sg u*X + sg v*Y + (sg u*sg v-R)*M)/2)))) =
      (D + R * (Y + P*Q*X) + (P*Q-R)*M) / 2 := by
  simp only [Fin.sum_univ_two,sg,ite_true,show (1:Bit) ≠ 0 by decide,ite_false]
  ring

lemma bitOff (i : I) (v : Obs I) (g : Obs I → ℝ) :
    ∑ u ∈ off {i} v, g u = ∑ k : Bit, g (Function.update v i k) := by
  simpa only [off_empty,sum_singleton,insert_empty_eq] using sum_off_insert (notMem_empty i) v g

lemma bitEval (N : ∑ u, law f u = 1) (Z : ∀ i, mean f i = 0) (P : nice f)
    (tb : t ≠ b) (ta : t ≠ a) (ab : a ≠ b) (yt : y ≠ t) (yb : y ≠ b) (ya : y ≠ a) :
    let R := co f t b
    let K' := co f t a * co f a b
    let S := co f t y
    let Z' := co f b y
    (1-R^2) * (Formula.sum {a,b} (.mul (.prob a {b}) (.mul (.prob b {t})
      (.sum {t} (.mul (.prob t {a}) (.prob y {t,b})))))).eval (law f) zer =
      ((1-R^2) + R * (Z'-R*S + K'*(S-R*Z')) + (K'-R)*tri f t b y) / 2 := by
  dsimp only
  have ofe (S : Finset I) (v : Obs I) : univ.filter (fun z : Obs I => ∀ i ∉ S, z i = v i) = off S v := rfl
  simp only [Formula.eval_sum,Formula.eval_mul,Formula.eval_prob,ofe]
  rw [sum_off_insert (show a ∉ ({b} : Finset I) by simpa using ab),bitOff]
  simp only [bitOff,mul_sum]
  refine Eq.trans ?_ (bitsum (co f t b) (co f t a) (co f a b) (1-co f t b ^ 2)
    (co f t y-co f t b * co f b y) (co f b y-co f t b * co f t y) (tri f t b y))
  simp only [mul_sum]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro u _
  let m := Function.update (Function.update (zer : Obs I) b v) a d
  let n := Function.update m t u
  have cy := cond2 N Z P t b y n (by simp [n,m,Function.update_of_ne,yt,ya,yb,sg,zer])
  rw [cond1 N Z,cond1 N Z,cond1 N Z,coSym f b t]
  rw [mul_left_comm (1 - _),mul_left_comm (1 - _),mul_left_comm (1 - _)]
  change _ * (_ * (_ * ((1 - co f t b ^ 2) * cond _ _ _ n))) = _
  rw [cy]
  have h0 : sg ((zer : Obs I) t) = 1 := by simp [sg,zer]
  simp only [n,m,Function.update_self,Function.update_of_ne ab.symm,
    Function.update_of_ne ta, Function.update_of_ne tb, Function.update_of_ne tb.symm,
    Function.update_of_ne ta.symm,h0]

lemma testOf {n : ℕ} {H : Graph (Fin n)} {s : Fin n → ℕ} (R : Ranked H s)
    {v : Fin 4 → Fin n} (j : Function.Injective v)
    (h : Formula.ValidAll H (F.map v) (v 0) (v 1)) :
    Test H (v 0) (v 3) (v 2) (v 1) := by
  intro f L P Z
  have a := h (fun _ => 2) (binModel L P) zer
  simp only [F,Formula.map,image_insert,image_singleton,Model.effect,forceLaw] at a
  have u := bitEval (total R L) Z P (t := v 0) (b := v 3) (a := v 2) (y := v 1)
    (j.ne (by decide)) (j.ne (by decide)) (j.ne (by decide))
    (j.ne (by decide)) (j.ne (by decide)) (j.ne (by decide))
  have l : (binModel L P).joint = law f := rfl
  rw [l] at a
  rw [a] at u
  have m := m1 (force f (v 0)) (v 1) zer
  rw [total R (L.forceL _),show sg ((zer : Obs (Fin n)) (v 1)) = 1 by simp [sg,zer]] at m
  dsimp only
  linarith only [u,congrArg (fun k => (1 - co f (v 0) (v 3) ^ 2) * k) m]

end

/-!
## Polynomial identities on lines

A recursive degree bound using divided differences suffices. A polynomial
nonzero somewhere is nonzero on a small positive interval. Applying this
fact to a line between two weight assignments allows a polynomial factor
to be cancelled even at points where that factor vanishes.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

def deg : ℕ → (ℝ → ℝ) → Prop
  | 0, g => ∀ u, g u = 0
  | n+1, g => ∀ a, ∃ d, deg n d ∧ ∀ u, g u = g a + (u-a)*d u

lemma dz (n : ℕ) : deg n (fun _ => 0) := by
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih,by intro; ring⟩

variable {n m : ℕ} {g h : ℝ → ℝ}
lemma dscale (u : deg n g) (a : ℝ) : deg n (fun x => a*g x) := by
  induction n generalizing g with
  | zero => exact fun x => by dsimp only; rw [u x,mul_zero]
  | succ n ih =>
    intro b
    obtain ⟨d,v,e⟩ := u b
    exact ⟨_,ih v,fun x => by dsimp only; rw [e x];ring⟩

lemma dadd (u : deg n g) (v : deg n h) : deg n (fun x => g x+h x) := by
  induction n generalizing g h with
  | zero => exact fun x => by dsimp only; rw [u x,v x,add_zero]
  | succ n ih =>
    intro b
    obtain ⟨d,s,e⟩ := u b
    obtain ⟨c,t,f⟩ := v b
    exact ⟨_,ih s t,fun x => by dsimp only; rw [e x,f x];ring⟩

lemma dup (u : deg n g) : deg (n+1) g := by
  induction n generalizing g with
  | zero => exact fun a => ⟨_,dz 0,fun x => by rw [u x,u a];ring⟩
  | succ n ih =>
    intro b
    obtain ⟨d,v,e⟩ := u b
    exact ⟨_,ih v,e⟩

lemma dmore (u : deg n g) (l : n ≤ m) : deg m g := by
  induction l with
  | refl => exact u
  | step _ ih => exact dup ih

lemma dmul (u : deg n g) (v : deg m h) : deg (n+(m+1)) (fun x => g x*h x) := by
  induction n generalizing g with
  | zero =>
    have e : (fun x => g x*h x) = (fun _ => 0) := by funext x; rw [u x,zero_mul]
    rw [e]; apply dz
  | succ n ih =>
    rw [Nat.succ_add]
    intro b
    obtain ⟨d,s,e⟩ := u b
    have a : ∃ c, deg m c ∧ ∀ x, h x = h b + (x-b)*c x := dup v b
    obtain ⟨c,t,f⟩ := a
    refine ⟨_,dadd (ih s) (dmore (dscale t (g b)) (by omega)),fun x => ?_⟩
    dsimp only
    rw [e x,f x]
    ring

def Small (P : ℝ → Prop) := ∃ b : ℝ, 0 < b ∧ ∀ x, 0 < x → x < b → P x
lemma smallAnd {P Q : ℝ → Prop} (p : Small P) (q : Small Q) : Small (fun x => P x ∧ Q x) := by
  obtain ⟨a,u,h⟩ := p
  obtain ⟨b,v,g⟩ := q
  exact ⟨min a b,lt_min u v, fun x l m =>
    ⟨h x l (lt_min_iff.mp m).1,g x l (lt_min_iff.mp m).2⟩⟩
lemma smallEx {P : ℝ → Prop} (p : Small P) : ∃ x, P x := by
  obtain ⟨a,u,h⟩ := p
  exact ⟨a/2,h _ (by linarith) (by linarith)⟩

lemma dneq (u : deg n g) {z : ℝ} (h : g z ≠ 0) : Small fun x => g x ≠ 0 := by
  induction n generalizing g with
  | zero => exact (h (u _)).elim
  | succ n ih =>
    by_cases no : ∃ a, 0 < a ∧ g a = 0
    · obtain ⟨a,l,k⟩ := no
      obtain ⟨d,v,e⟩ := u a
      have q : d z ≠ 0 := by intro p;apply h;rw [e,k,p];ring
      obtain ⟨b,t,f⟩ := ih v q
      refine ⟨min a b,lt_min l t,fun x hx m => ?_⟩
      dsimp only
      rw [e,k,zero_add]
      exact mul_ne_zero (sub_ne_zero.mpr (lt_min_iff.mp m).1.ne) (f x hx (lt_min_iff.mp m).2)
    exact ⟨1,zero_lt_one,fun x l _ k => no ⟨x,l,k⟩⟩

def Pol (g : ℝ → ℝ) := ∃ n, deg n g
lemma pc (a : ℝ) : Pol (fun _ => a) :=
  ⟨1,fun _ => ⟨_,dz 0,fun _ => by ring⟩⟩
lemma pid : Pol (fun x => x) :=
  ⟨2,fun _ => ⟨fun _ => 1,fun _ => ⟨_,dz 0,fun _ => by ring⟩,fun _ => by ring⟩⟩
lemma Pol.add (a : Pol g) (b : Pol h) : Pol (fun x => g x + h x) := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  exact ⟨i+j,dadd (dmore p (by omega)) (dmore q (by omega))⟩
lemma Pol.mul (a : Pol g) (b : Pol h) : Pol (fun x => g x * h x) := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  exact ⟨_,dmul p q⟩
lemma Pol.sub (a : Pol g) (b : Pol h) : Pol (fun x => g x - h x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add ((pc (-1)).mul b)

lemma psum {A : Type} (S : Finset A) {g : ℝ → A → ℝ} (p : ∀ i, Pol (fun x => g x i)) :
    Pol (fun x => ∑ i ∈ S, g x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pc 0
  | @insert i S d ih => simp only [sum_insert d]; exact (p i).add ih
lemma pprod {A : Type} (S : Finset A) {g : ℝ → A → ℝ} (p : ∀ i, Pol (fun x => g x i)) :
    Pol (fun x => ∏ i ∈ S, g x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using pc 1
  | @insert i S d ih => simp only [prod_insert d]; exact (p i).mul ih

def PW (g : W I → ℝ) := ∀ w : ℝ → W I, (∀ i j, Pol fun x => w x i j) →
    Pol (fun x => g (w x))

variable {u v : W I → ℝ}
omit [Fintype I] [DecidableEq I] in
lemma PW.mul (a : PW u) (b : PW v) : PW (fun w => u w * v w) :=
  fun w h => (a w h).mul (b w h)
omit [Fintype I] [DecidableEq I] in
lemma PW.add (a : PW u) (b : PW v) : PW (fun w => u w + v w) :=
  fun w h => (a w h).add (b w h)
omit [Fintype I] [DecidableEq I] in
lemma PW.sub (a : PW u) (b : PW v) : PW (fun w => u w - v w) :=
  fun w h => (a w h).sub (b w h)
omit [Fintype I] [DecidableEq I] in
lemma pwconst (a : ℝ) : PW (fun _ : W I => a) := fun _ _ => pc a

omit [Fintype I] [DecidableEq I] in
lemma PW.cancel (a : PW u) (b : PW v) (h : ∀ w, u w * v w = 0)
    {w₀ : W I} (p : u w₀ ≠ 0) (w : W I) : v w = 0 := by
  let l := fun (x : ℝ) i j => w₀ i j + x*(w i j - w₀ i j)
  have hl : ∀ i j, Pol (fun x => l x i j) := fun i j => (pc _).add (pid.mul (pc _))
  have h0 : l 0 = w₀ := by funext i j; simp [l]
  have h1 : l 1 = w := by funext i j; simp [l]
  by_contra k
  obtain ⟨i,g⟩ := a l hl
  obtain ⟨j,f⟩ := b l hl
  obtain ⟨x,hx,hy⟩ := smallEx (smallAnd (dneq g (z := 0) (by rwa [h0]))
    (dneq f (z := 1) (by rwa [h1])))
  exact mul_ne_zero hx hy (h _)

omit [DecidableEq I] in
lemma pLaw {m : ℝ → K I} (hm : ∀ i u, Pol fun x => m x i u) (z : Obs I) :
    Pol (fun x => law (m x) z) := by
  unfold law tab
  simp only [div_eq_mul_inv]
  apply pprod
  intro i
  exact ((pc 1).add ((pc _).mul (hm _ _))).mul (pc _)

omit [Fintype I] [DecidableEq I] in
lemma pLin (G : Graph I) {w : ℝ → W I} (hw : ∀ i j, Pol fun x => w x i j) (i : I) (z : Obs I) :
    Pol fun x => lin G (w x) i z := by
  unfold lin
  apply psum
  intro j
  exact (hw i j).mul (pc _)

lemma pwC (G : Graph I) (i j : I) : PW fun w => c G w i j := by
  intro w h
  unfold c co E
  apply psum
  intro u
  exact (pLaw (pLin G h) u).mul (pc _)
lemma pwP (G : Graph I) (i j : I) : PW fun w => p G w i j := by
  intro w h
  unfold p mean E
  apply psum
  intro u
  refine (pLaw ?_ u).mul (pc _)
  intro k z
  by_cases d : k = i
  · simp only [force,d,ite_true]; apply pc
  simp only [force,ite_eq_right d]
  exact pLin G h _ _

end

/-!
## The identity for arbitrary weights

Scaling towards zero makes every table positive. Global sign symmetry
kills the third moment in the linear family. Extend the resulting equation
to all weights by applying the polynomial lemma on each such line.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

lemma smAll {A : Type} [Fintype A] {P : ℝ → A → Prop}
    (h : ∀ a, Small fun x => P x a) : Small fun x => ∀ a, P x a := by
  classical
  suffices ∀ S : Finset A, Small fun x => ∀ a ∈ S, P x a by simpa using this univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert i S d ih =>
    simp only [forall_mem_insert]
    exact smallAnd (h i) ih

def scale (f : K I) (x : ℝ) : K I := fun i u => x * f i u
lemma smNice (f : K I) : Small fun x => nice (scale f x) := by
  unfold nice
  apply smAll
  intro i
  apply smAll
  intro u
  apply smAll
  intro v
  let c := sg v * f i u
  by_cases h : c < 0
  · refine ⟨1 / (-c),div_pos zero_lt_one (neg_pos.mpr h),fun x hx l => ?_⟩
    have k := (lt_div_iff₀ (neg_pos.mpr h)).mp l
    unfold tab scale
    unfold c at k
    linarith
  refine ⟨1,zero_lt_one,fun x hx _ => ?_⟩
  have k := mul_nonneg hx.le (le_of_not_gt h)
  unfold tab scale
  unfold c at k
  linarith

def flipB (x : Bit) : Bit := if x = 0 then 1 else 0
lemma flipS (x : Bit) : sg (flipB x) = -sg x := by
  unfold sg flipB; split <;> norm_num

lemma triLin (G : Graph I) (w : W I) (i j k : I) : tri (lin G w) i j k = 0 := by
  let e : Obs I ≃ Obs I :=
    ⟨fun u l => flipB (u l),fun u l => flipB (u l),
      fun u => funext fun l => (show ∀ x, flipB (flipB x) = x by decide) (u l),
      fun u => funext fun l => (show ∀ x, flipB (flipB x) = x by decide) (u l)⟩
  have neg (u : Obs I) (m : I) : sg (e u m) = -sg (u m) := flipS _
  have l (u : Obs I) : law (lin G w) (e u) = law (lin G w) u := by
    simp [law,tab,lin,neg,sum_neg_distrib]
  let F := fun u : Obs I => law (lin G w) u * (sg (u i) * sg (u j) * sg (u k))
  have a : ∑ u, F u = -(∑ u, F u) := by
    trans ∑ u, F (e u)
    · exact (e.sum_comp F).symm
    simp [F,l,neg,sum_neg_distrib]
  change ∑ u, F u = 0
  linarith

def kk (G : Graph I) (t b a : I) (w : W I) := c G w t a * c G w a b
lemma pwK (G : Graph I) (t b a : I) : PW (kk G t b a) :=
  (pwC G t a).mul (pwC G a b)
def err (R K' S Z : ℝ) := Z-R*S + K'*(S-R*Z)
omit [Fintype I] [DecidableEq I] in
lemma pwErr {u v g h : W I → ℝ} (a : PW u) (b : PW v) (d : PW g) (e : PW h) :
    PW (fun w => err (u w) (v w) (g w) (h w)) :=
  (e.sub (a.mul d)).add (b.mul (d.sub (a.mul e)))

lemma identityW (R : Ranked G r) (T : Test G t b a y) (w : W I) :
    (1-c G w t b ^ 2) * p G w t y =
    c G w t b * err (c G w t b) (kk G t b a w) (c G w t y) (c G w b y) := by
  let d := fun w : W I => (1-c G w t b * c G w t b) * p G w t y -
    c G w t b * err (c G w t b) (kk G t b a w) (c G w t y) (c G w b y)
  have u := pwC G t b
  have hp : PW d := (((pwconst 1).sub (u.mul u)).mul (pwP G t y)).sub
    (u.mul (pwErr u (pwK G t b a) (pwC G t y) (pwC G b y)))
  let l := fun (x : ℝ) i j => x * w i j
  obtain ⟨n,hn⟩ := hp l (fun _ _ => pid.mul (pc _))
  have z : d (l 1) = 0 := by
    by_contra h
    obtain ⟨x,k,q⟩ := smallEx (smallAnd (dneq hn h) (smNice (lin G w)))
    apply k
    have e : scale (lin G w) x = lin G (l x) := by
      funext i v; simp only [scale,lin,l,mul_sum,mul_assoc]
    rw [e] at q
    have m := T _ (linL G (l x)) q (linMean R _)
    dsimp only at m
    rw [triLin,mul_zero,add_zero, pow_two] at m
    exact sub_eq_zero.mpr m
  have l1 : l 1 = w := by funext i j; simp [l]
  rw [l1] at z
  rw [pow_two]
  exact sub_eq_zero.mp z

end

/-!
## Consequences of the identity

Isolating B rules out a directed T-to-Y walk avoiding B. After cancelling
the T-B moment, isolating T rules out a fork between B and Y in the cut
graph. The remaining equation at weight 2 forces the zero factors needed
for separation. The case where the product through A equals the T-B moment
uses two separate substitutions in that equality.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

omit [Fintype I] [DecidableEq I] in
lemma Fork.sub {H : Graph I} (s : H.Sub G) (h : Fork H x y) : Fork G x y := by
  obtain ⟨w,u,v⟩ := h
  exact ⟨w,u.sub s,v.sub s⟩

omit [Fintype I] in
lemma noStart (n : x ≠ y) : ¬Walk (cut G x) x y := by
  intro h
  induction h with
  | refl => exact n rfl
  | @step i j _ e ih =>
    exact ih (by intro k; exact (mem_sdiff.mp e).2 (mem_singleton.mpr k.symm))

omit [Fintype I] in
lemma crossBar (n : x ≠ z) (h : Walk (bar G {z}) x y) : Walk (cut G z) x y := by
  have d : ∀ i, Walk (bar G {z}) x i → i ≠ z := by
    intro i l
    cases l with
    | refl => exact n
    | step _ e => intro p; simp [bar,p] at e
  induction h with
  | refl => exact .refl
  | @step i j p e ih =>
    have h := d j (p.step e)
    simp [bar,h] at e
    exact ih.step (mem_sdiff.mpr ⟨e,by simpa using d _ p⟩)

omit [Fintype I] in
lemma cutLin (G : Graph I) (z : I) (w : W I) :
    lin G (fun i j => if j = z then 0 else w i j) = lin (cut G z) w := by
  funext i u
  unfold lin
  rw [sumCut G i z _ (by simp)]
  apply sum_congr rfl
  intro j hj
  simp [show j ≠ z by simpa using (mem_sdiff.mp hj).2]

variable (R : Ranked G r) (J : Function.Injective r)
include R J
lemma partialZero (u : t ≠ a) (v : b ≠ a)
    (h : ∀ w, kk G t b a w = c G w t b) : DSep G {t} {b} {a} := by
  have l := h (iso a twoW)
  rw [kk,isoZ R J _ v,mul_zero,isoC R J _ u v] at l
  have k := h (fun i j => if j = a then 0 else twoW i j)
  unfold kk c at k
  rw [cutLin] at k
  change c (cut G a) twoW t a * c (cut G a) twoW a b = c (cut G a) twoW t b at k
  rw [← l] at k
  apply sep1 (noF (cutRank R a) J l.symm)
  rcases mul_eq_zero.mp k with q|q
  · exact .inl (noF (cutRank R a) J q)
  exact .inr (fun f => noF (cutRank R a) J q f.sym)

lemma pathCut (T : Test G t b a y) (tb : t ≠ b) (yb : y ≠ b) :
    ¬Walk (cut G b) t y := by
  apply noP (cutRank R b)
  have h := identityW R T (iso b twoW)
  rw [cs G _ t b,isoZ R J _ tb,isoP R _ yb] at h
  simpa using h

lemma errZero (T : Test G t b a y) (q : Fork G t b) (h : ¬Walk G t y) :
    ∀ w, err (c G w t b) (kk G t b a w) (c G w t y) (c G w b y) = 0 := by
  refine (pwC G t b).cancel
    (pwErr (pwC G t b) (pwK G t b a) (pwC G t y) (pwC G b y)) ?_
    (show c G twoW t b ≠ 0 by linarith [cpos R J q])
  intro w
  have a := identityW R T w
  rw [pzero R w h,mul_zero] at a
  exact a.symm

lemma errSep {D : W I → ℝ} (tb : t ≠ b) (ty : t ≠ y)
    (e : ∀ w, err (c G w t b) (D w) (c G w t y) (c G w b y) = 0) :
    ¬Fork (cut G t) b y := by
  have v := e (iso t twoW)
  rw [err,isoZ R J _ tb.symm,isoZ R J _ ty.symm,isoC R J _ tb.symm ty.symm] at v
  exact noF (cutRank R t) J (by simpa using v)

lemma frontR (T : Test G t b a y) (tb : t ≠ b) (ty : t ≠ y)
    (u : Walk G t b) (by' : Walk G b y) : ¬Fork (cut G t) t b := by
  intro k
  have f := errSep (cutRank R t) J tb ty
    (errZero (cutRank R t) J (T.down (cutSub G t)) k (noStart ty))
  have n : ¬Walk G b t := fun bt =>
    (not_lt_of_ge (bt.lt R tb.symm).le) (u.lt R tb)
  apply f
  have aux : ∀ j, Walk G b j → Walk (cut (cut G t) t) b j := by
    intro j h
    induction h with
    | refl => exact .refl
    | @step i j p e ih =>
      have v : i ∉ ({t} : Finset I) := fun a => n (mem_singleton.mp a ▸ p)
      exact ih.step (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨e,v⟩,v⟩)
  exact ⟨b,.refl,aux _ by'⟩

omit J in
lemma largeP (h : Walk G t b) (tb : t ≠ b) : 1 < p G twoW t b := by
  obtain ⟨j,e,k⟩ := h.last tb
  have nn (i : I) (hi : i ∈ G b) : 0 ≤ p G twoW t i := by
    by_cases f : Walk G t i
    · exact le_trans zero_le_one (ppos R f)
    rw [pzero R _ f]
  rw [pstep R _ tb.symm]
  exact lt_of_lt_of_le (show 1 < twoW b j * p G twoW t j by
    change 1 < 2 * p G twoW t j; linarith [ppos R k])
    (single_le_sum (f := fun i => twoW b i * p G twoW t i)
      (fun i hi => mul_nonneg (by norm_num [twoW]) (nn i hi)) e)

lemma kkZero (h : kk G t b a twoW = 0) :
    DSep G {t} {a} ∅ ∨ DSep G {b} {a} ∅ := by
  rcases mul_eq_zero.mp h with e|e
  · exact .inl (sep0 (noF R J e))
  exact .inr (sep0 fun f => noF R J e f.sym)

omit R J in
lemma keyAlg {u d m s : ℝ} (hu : 1 < u) (hd : 0 ≤ d) (hm : 0 ≤ m)
    (hs : s ≠ 0) (h : err (d+u) m s (s*u) = 0) : m = 0 ∧ d = 0 := by
  have k : (d+m*((d+u)*u-1))*s = 0 := by unfold err at h; linarith
  have e := (mul_eq_zero.mp k).resolve_right hs
  have pos : 0 < (d+u)*u-1 := by nlinarith
  have v := mul_nonneg hm pos.le
  have q : m*((d+u)*u-1) = 0 := by linarith
  exact ⟨(mul_eq_zero.mp q).resolve_right pos.ne',by linarith⟩

lemma errResult {D : W I → ℝ} (tb : t ≠ b) (ty : t ≠ y) (yb : y ≠ b)
    (e : ∀ w, err (c G w t b) (D w) (c G w t y) (c G w b y) = 0)
    (m : 0 ≤ D twoW) (n : ¬Walk G t y) (u : Walk G t b) :
    (¬Fork G t y ∧ ¬Fork G b y) ∨
      (D twoW = 0 ∧ ¬Fork (cut G t) t b ∧ DSep G {b} {y} {t}) := by
  have f := errSep R J tb ty e
  have z (w : W I) : c G w b y = c G w t y * p G w t b := by
    rw [cs,splitC R J w n tb.symm yb,czero (cutRank R t) J w
      (fun h => f h.sym),zero_add]
  by_cases s : c G twoW t y = 0
  · exact .inl ⟨noF R J s,noF R J (by rw [z,s,zero_mul])⟩
  have h := e twoW
  rw [z,decomp R J _ tb.symm] at h
  obtain ⟨j,d⟩ := keyAlg (largeP R u tb) (cnon (cutRank R t) J) m s h
  have g := noF (cutRank R t) J d
  exact .inr ⟨j,g,sep1aux f (fun h => g h.sym)⟩

end

/-!
## Cases with a T-B fork

When T causes Y, first prove that every directed walk passes through B and
that T and B are separated after cutting the outgoing edges of T. Subtract
the contribution through B. This reduces the equation to one on the graph
with the outgoing edges of B cut.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

def Result (G : Graph I) (t b a y : I) :=
  (DSep G {t} {y} {b} ∧ DSep (cut G t) {t} {y} ∅) ∨
  ((DSep G {t} {a} ∅ ∨ DSep G {b} {a} ∅) ∧
    t ∉ ancestors (bar G {b}) {y} ∧ DSep (cut G t) {t} {b} ∅ ∧
      DSep (cut G b) {b} {y} {t}) ∨
  (t ∉ ancestors G {y} ∧ DSep G {t} {b} {a} ∧ DSep G {b} {y} ∅) ∨
  (t ∉ ancestors G {y} ∧ (DSep G {t} {a} ∅ ∨ DSep G {b} {a} ∅) ∧
    (DSep G {t} {b} ∅ ∨ DSep G {b} {y} {t})) ∨
  (t ∉ ancestors G {y} ∧ DSep G {t} {b} ∅ ∧ DSep G {b} {y} {t})

omit [Fintype I] in
lemma pass (h : Walk G x y) (z : I) :
    Walk (cut G z) x y ∨ Walk G x z ∧ Walk G z y := by
  induction h with
  | refl => exact .inl .refl
  | @step i j h e ih =>
    by_cases d : i = z
    · subst i; exact .inr ⟨h,.edge e⟩
    rcases ih with k|⟨u,v⟩
    · exact .inl (k.step (mem_sdiff.mpr ⟨e,by simpa using d⟩))
    exact .inr ⟨u,v.step e⟩

omit [Fintype I] in
lemma endCut {w : I} (h : Walk G x y) (R : Ranked G r) (m : r y ≤ r w) :
    Walk (cut G w) x y := by
  induction h with
  | refl => exact .refl
  | @step i j h e ih =>
    have n := lt_of_lt_of_le (R j i e) m
    exact (ih n.le).step (mem_sdiff.mpr ⟨e,by
      rw [mem_singleton]; intro k; subst i; omega⟩)

lemma firstOf (s : ¬Fork G t y) (z : ¬Fork G b y) : Result G t b a y :=
  .inl ⟨sep1 (fun h => s (h.sub (cutSub _ _)))
    (.inr fun h => z (h.sub (cutSub _ _)).sym),sep0 (fun h => s (h.sub (cutSub _ _)))⟩

variable (R : Ranked G r) (J : Function.Injective r)
include R J

lemma noEffect (T : Test G t b a y) (tb : t ≠ b) (ty : t ≠ y) (yb : y ≠ b)
    (ta : t ≠ a) (ba : b ≠ a) (n : ¬Walk G t y) (q : Fork G t b) : Result G t b a y := by
  have ny : t ∉ ancestors G {y} := fun h => n (ancOne h)
  have e := errZero R J T q n
  by_cases u : Walk G t b
  · rcases errResult R J tb ty yb e
      (mul_nonneg (cnon R J) (cnon R J)) n u with ⟨s,z⟩|⟨m,_,f⟩
    · exact firstOf s z
    exact .inr (.inr (.inr (.inl ⟨ny,kkZero R J m,.inr f⟩)))
  have f := errSep R J tb ty e
  have z (w : W I) : c G w b y = 0 := by
    rw [cs,splitC R J w n tb.symm yb,czero (cutRank R t) J w
      (fun h => f h.sym),pzero R w u];ring
  have g := noF R J (z twoW)
  by_cases s : Fork G t y
  · have k : ∀ w, kk G t b a w = c G w t b := by
      intro w
      apply sub_eq_zero.mp
      refine (pwC G t y).cancel ((pwK G t b a).sub (pwC G t b)) ?_
        (show c G twoW t y ≠ 0 by linarith [cpos R J s]) w
      intro v
      have m := e v
      rw [err,z] at m
      linarith
    exact .inr (.inr (.inl ⟨ny,partialZero R J ta ba k,sep0 g⟩))
  exact firstOf s g

lemma causal (T : Test G t b a y) (tb : t ≠ b) (ty : t ≠ y) (yb : y ≠ b)
    (h : Walk G t y) : Result G t b a y := by
  have n := pathCut R J T tb yb
  obtain ⟨u,v⟩ := (pass h b).resolve_left n
  have d := frontR R J T tb ty u v
  have lt := u.lt R tb
  have nt : ¬Walk G b t := fun h => (not_lt_of_ge lt.le) (h.lt R tb.symm)
  have rB (w : W I) : c G w t b = c (cut G b) w t b := before R J w lt.le le_rfl
  have rT (w : W I) : c G w t b = p G w t b := by
    rw [decomp R J w tb.symm,czero (cutRank R t) J w d,zero_add]
  have pt (w : W I) : p G w t y = c G w t b * p G w b y := by
    rw [splitP R w yb nt,pzero (cutRank R b) w n,zero_add,rT]
  have st (w : W I) : c G w t y = c (cut G b) w t y + c G w t b * p G w b y := by
    rw [splitC R J w nt yb ty,cs G w b t]
  have e : ∀ w, err (c (cut G b) w t b) (kk G t b a w) (c (cut G b) w t y)
      (c (cut G b) w b y) = 0 := by
    have pos := cpos R J (show Fork G t b from ⟨t,.refl,u⟩)
    refine (pwC G t b).cancel
      (pwErr (pwC _ t b) (pwK G t b a) (pwC _ t y) (pwC _ b y)) ?_
      (show c G twoW t b ≠ 0 by linarith)
    intro w
    have l := identityW R T w
    rw [pt,st,decomp R J w yb] at l
    rw [← rB]
    unfold err at *
    linarith only [l]
  rcases errResult (cutRank R b) J tb ty yb e (mul_nonneg (cnon R J) (cnon R J))
      n (endCut u R le_rfl) with ⟨s,z⟩ | ⟨m,_,g⟩
  · have k := st twoW
    rw [czero (cutRank R b) J _ s,zero_add,← pt,decomp R J _ ty.symm] at k
    have j : c (cut G t) twoW t y = 0 := by linarith
    exact .inl ⟨sep1 s (.inr fun h => z h.sym),sep0 (noF (cutRank R t) J j)⟩
  exact .inr (.inl ⟨kkZero R J m,fun i => n (crossBar tb (ancOne i)),sep0 d,g⟩)

end

/-!
## Fourth moments

For the remaining case use equal, strictly positive linear coefficients.
A fourth moment is nonnegative. It is positive for two pairs of vertices
whose forks can be followed back separately. Paint records the hypotheses
that keep the two pairs separate in the induction.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

def uni (v : ℝ) : W I := fun _ _ => v
def four (f : K I) (i j k l : I) :=
  E (law f) fun u => sg (u i) * sg (u j) * sg (u k) * sg (u l)

lemma fourA (f : K I) (i j k l : I) :
    four f i j k l = four f j i k l := by
  unfold four
  congr 1
  funext u; ring

lemma fourB (f : K I) (i j k l : I) :
    four f i j k l = four f k l i j := by
  unfold four
  congr 1
  funext u; ring

lemma fourC (f : K I) (i j k l : I) :
    four f i j k l = four f i j l k := by
  unfold four
  congr 1
  funext u; ring

lemma fourD (f : K I) (i j k : I) :
    four f i j k k = co f i j := by simp only [four,co,mul_assoc, sq,mul_one]

lemma fourE (f : K I) (i j k : I) :
    four f i j k i = co f j k := by
  unfold four co
  congr 1
  funext u
  calc
    _ = sg (u i)*sg (u i)*(sg (u j)*sg (u k)) := by ring
    _ = _ := by rw [sq,one_mul]

variable (R : Ranked G r) (J : Function.Injective r) {v : ℝ} (V : 0 < v)
include R J V
lemma corrGood (i j : I) :
    0 ≤ c G (uni v) i j ∧ (Fork G i j → 0 < c G (uni v) i j) := by
  refine pairInd (P := fun i j => 0 ≤ c G (uni v) i j ∧
    (Fork G i j → 0 < c G (uni v) i j)) J ?_ ?_ ?_ i j
  · intro i; rw [cdiag R]; simp
  · intro i j h; rw [cs]; exact ⟨h.1,fun f => h.2 f.sym⟩
  intro i j l ih
  rw [cstep R _ l]
  have nn (k : I) (e : k ∈ G j) : 0 ≤ uni v j k * c G (uni v) i k :=
    mul_nonneg V.le (ih k (R j k e)).1
  refine ⟨sum_nonneg nn,fun h => sum_pos' nn ?_⟩
  obtain ⟨k,e,hk⟩ := h.last R (by rintro rfl;omega) l.le
  exact ⟨k,e,mul_pos V ((ih k (R _ _ e)).2 hk)⟩

omit J V in
lemma fourStep {i j k l : I} (a : r i < r l) (b : r j < r l) (c : r k < r l) :
    four (lin G (uni v)) i j k l =
      ∑ m ∈ G l, v * four (lin G (uni v)) i j k m := by
  unfold four
  rw [regress R (linL G _) l (fun u => sg (u i)*sg (u j)*sg (u k)) (by
    intro m h u d
    rw [Function.update_of_ne (show i ≠ m by rintro rfl; omega),
      Function.update_of_ne (show j ≠ m by rintro rfl; omega),
      Function.update_of_ne (show k ≠ m by rintro rfl; omega)])]
  simp only [lin,uni,E,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl; intros; ring

def Paint (G : Graph I) (t b i j : I) :=
  Fork G i j ∧ (Walk G i t ∨ Walk G j t) ∧ ¬Fork G b i ∧ ¬Fork G b j
omit R J V [Fintype I] [DecidableEq I] in
lemma Paint.sym {i j : I} (h : Paint G t b i j) : Paint G t b j i :=
  ⟨h.1.sym,h.2.1.symm,h.2.2.2,h.2.2.1⟩
omit R J V [Fintype I] [DecidableEq I] in
lemma Paint.diff {i j k : I} (h : Paint G t b i j) (u : Paint G b t k i) : False := by
  apply u.2.2.2
  obtain ⟨w,l,m⟩ := h.1
  exact ⟨w,h.2.1.elim l.trans m.trans,l⟩
omit R J V [Fintype I] [DecidableEq I] in
lemma Paint.move {i j k : I} (h : Paint G t b i j) (e : k ∈ G j) (p : Fork G i k) :
    Paint G t b i k :=
  ⟨p,h.2.1.imp_right (Walk.edge e).trans,h.2.2.1,fun q => h.2.2.2 (q.extend e)⟩

def Fine (G : Graph I) (v : ℝ) (i j k l : I) :=
  0 ≤ four (lin G (uni v)) i j k l ∧
  (∀ t b, Paint G t b i j → Paint G b t k l → 0 < four (lin G (uni v)) i j k l)

lemma fourGood (i j k l : I) : Fine G v i j k l := by
  suffices ∀ n i j k l, r i + r j + r k + r l < n → Fine G v i j k l by
    exact this _ i j k l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    have last (i j k l : I) (h : r i + r j + r k + r l < n+1)
        (a : r i ≤ r l) (b : r j ≤ r l) (c : r k ≤ r l) : Fine G v i j k l := by
      unfold Fine
      by_cases d : k = l
      · subst l
        rw [fourD]
        exact ⟨(corrGood R J V _ _).1,fun _ _ u _ => (corrGood R J V _ _).2 u.1⟩
      by_cases e : i = l
      · subst l
        rw [fourE]
        exact ⟨(corrGood R J V _ _).1,fun _ _ p q => (p.diff q).elim⟩
      by_cases f : j = l
      · subst l
        rw [fourA,fourE]
        exact ⟨(corrGood R J V _ _).1,fun _ _ p q => (p.sym.diff q).elim⟩
      have al := lt_of_le_of_ne a (J.ne e)
      have bl := lt_of_le_of_ne b (J.ne f)
      have cl := lt_of_le_of_ne c (J.ne d)
      rw [fourStep R al bl cl]
      have aux (m : I) (em : m ∈ G l) : Fine G v i j k m :=
        ih i j k m (by have := R _ _ em; omega)
      have nn (m : I) (em : m ∈ G l) : 0 ≤ v * four (lin G (uni v)) i j k m :=
        mul_nonneg V.le (aux m em).1
      refine ⟨sum_nonneg nn,fun t b u w => sum_pos' nn ?_⟩
      obtain ⟨m,em,s⟩ := w.1.last R d c
      exact ⟨m,em,mul_pos V ((aux m em).2 t b u (w.move em s))⟩
    intro i j k l h
    have swap (i j k l : I) (h : Fine G v k l i j) : Fine G v i j k l := by
      unfold Fine
      rw [fourB]
      exact ⟨h.1,fun t b u w => h.2 b t w u⟩
    have half (i j k l : I) (h : r i + r j + r k + r l < n+1)
        (m : max (r i) (r j) ≤ max (r k) (r l)) : Fine G v i j k l := by
      rcases le_total (r k) (r l) with t|t
      · exact last _ _ _ _ h (by omega) (by omega) t
      have e := last i j l k (by omega) (by omega) (by omega) t
      unfold Fine
      rw [fourC]
      exact ⟨e.1, fun t b u w => e.2 t b u w.sym⟩
    rcases le_total (max (r i) (r j)) (max (r k) (r l)) with s|s
    · exact half _ _ _ _ h s
    exact swap _ _ _ _ (half _ _ _ _ (by omega) s)

end

/-!
## A perturbation at one vertex

Add a small multiple of a centered parent-sign product at d. The change
in the joint law is odd under simultaneous sign reversal. Thus all even
moments are unchanged. Centering the product also preserves zero means.
The last lemma proves invariance of the outcome mean when T is absent
from its ancestors by eliminating the descendants of T first.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

variable {i j d : I} {v h : ℝ}

def delta (G : Graph I) (v : ℝ) (d i j : I) : K I :=
  fun k u => if k = d then sg (u i) * sg (u j) - c G (uni v) i j else 0

def pert (G : Graph I) (v h : ℝ) (d i j : I) : K I :=
  fun k u => lin G (uni v) k u + h * delta G v d i j k u

lemma pertL (ei : i ∈ G d) (ej : j ∈ G d) : Loc G (pert G v h d i j) := by
  intro k u w l
  unfold pert
  rw [linL G _ k u w l]
  by_cases e : k = d
  · subst k; simp [delta,l _ ei,l _ ej]
  simp [delta,e]

lemma choosePert (G : Graph I) (d i j : I) :
    ∃ v h, 0 < v ∧ 0 < h ∧ nice (pert G v h d i j) := by
  obtain ⟨m,l,g⟩ := smNice (lin G (uni 1))
  let v := m/2
  have nv : nice (lin G (uni v)) := by
    have e : scale (lin G (uni 1)) v = lin G (uni v) := by
      funext k u; simp only [scale,lin,uni,one_mul,mul_sum]
    rw [← e]
    exact g v (by unfold v; linarith) (by unfold v; linarith)
  have s : Small fun h => nice (pert G v h d i j) := by
    unfold nice
    apply smAll
    intro k
    apply smAll
    intro u
    apply smAll
    intro a
    let b := tab (lin G (uni v)) k u a
    let t := sg a * delta G v d i j k u / 2
    have eq (x : ℝ) : tab (pert G v x d i j) k u a = b+x*t := by
      unfold b t tab pert;ring
    have nb : 0 < b := nv _ _ _
    by_cases n : t < 0
    · refine ⟨b/(-t),div_pos nb (neg_pos.mpr n),fun x hx lt => ?_⟩
      have l := (lt_div_iff₀ (neg_pos.mpr n)).mp lt
      dsimp only; rw [eq]; linarith
    exact ⟨1,zero_lt_one,fun x hx _ => by
      dsimp only; rw [eq]; exact add_pos_of_pos_of_nonneg nb (mul_nonneg hx.le (le_of_not_gt n))⟩
  obtain ⟨n,p,k⟩ := s
  exact ⟨v,n/2,by unfold v;linarith,by linarith,k _ (by linarith) (by linarith)⟩

def negE : Obs I ≃ Obs I :=
  ⟨fun u l => flipB (u l),fun u l => flipB (u l),
    fun u => funext fun l => (show ∀ x, flipB (flipB x) = x by decide) (u l),
    fun u => funext fun l => (show ∀ x, flipB (flipB x) = x by decide) (u l)⟩
omit [Fintype I] [DecidableEq I] in
lemma negS (u : Obs I) (i : I) : sg (negE u i) = -sg (u i) := flipS _

lemma evenE (g : Obs I → ℝ) (e : ∀ u, g (negE u) = g u) :
    E (law (pert G v h d i j)) g = E (law (lin G (uni v))) g := by
  let f := pert G v h d i j
  let l := lin G (uni v)
  let A (u : Obs I) := ∏ k ∈ univ.erase d, tab l k u (u k)
  have diff (u : Obs I) :
      law f u - law l u = A u * (sg (u d) * h * delta G v d i j d u / 2) := by
    unfold law
    rw [← prod_erase_mul _ _ (mem_univ d), ← prod_erase_mul univ (fun k => tab l k u (u k)) (mem_univ d)]
    have q : ∏ k ∈ univ.erase d, tab f k u (u k) = A u := by
      apply prod_congr rfl
      intro k hk
      simp [tab,f,l,pert,delta,(mem_erase.mp hk).1]
    rw [q]
    change A u * tab f d u (u d) - A u * tab l d u (u d) = _
    unfold tab f pert l;ring
  have sym (u : Obs I) : A (negE u) = A u := by
    simp [A,tab,l,lin,negS,sum_neg_distrib]
  let F := fun u => (law f u - law l u) * g u
  have k : ∑ u, F u = -(∑ u, F u) := by
    trans ∑ u, F (negE u)
    · exact (negE.sum_comp F).symm
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro u _
    simp [F,diff,sym,e,delta,negS]; ring
  change E (law f) g = E (law l) g
  simp only [F,sub_mul,sum_sub_distrib] at k
  unfold E
  linarith

lemma evenCo : co (pert G v h d i j) x y = c G (uni v) x y :=
  evenE _ (by intro; simp only [negS,neg_mul_neg])

lemma evenFour (k l : I) :
    four (pert G v h d i j) x y k l = four (lin G (uni v)) x y k l :=
  evenE _ (by intro; simp [negS])

lemma meanPert (R : Ranked G r) (ei : i ∈ G d) (ej : j ∈ G d) (x : I) :
    mean (pert G v h d i j) x = 0 := by
  let F := pert G v h d i j
  have L : Loc G F := pertL ei ej
  change mean F x = 0
  induction x using WellFounded.induction (measure r).wf with
  | h x ih =>
    rw [reg1 R L]
    have eq : F x = fun u => lin G (uni v) x u + h * delta G v d i j x u := rfl
    rw [eq]
    have first : E (law F) (lin G (uni v) x) = 0 := by
      change (E _ fun u => ∑ k ∈ G x, v * sg (u k)) = 0
      rw [Esum]
      apply sum_eq_zero
      intro k e
      rw [Escale,show E (law F) (fun u => sg (u k)) = 0 from ih k (R x k e),mul_zero]
    have second : E (law F) (delta G v d i j x) = 0 := by
      by_cases e : x = d
      · have q : co F i j = c G (uni v) i j := evenCo
        unfold co E at q
        simp only [delta,e,ite_true,E,mul_sub,sum_sub_distrib,q,← sum_mul,total R L,one_mul,sub_self]
      simp [E,delta,e]
    unfold E at first second ⊢
    simp only [mul_add,sum_add_distrib,first,zero_add]
    change (E (law F) fun u => h * delta G v d i j x u) = 0
    rw [Escale]
    exact mul_eq_zero_of_right _ second


lemma unforced (R : Ranked G r) (L : Loc G f) (n : ¬Walk G t y) :
    mean (force f t) y = mean f y := by
  classical
  let s := fun i => if Walk G t i then r y + 1 + r i else r i
  have H : Ranked G s := by
    intro i j e
    have h := R i j e
    by_cases u : Walk G t j
    · simp [s,u,u.step e,h]
    simp only [s,ite_eq_right u]
    split <;> omega
  have le : s y < s t := by
    simp [s,n,show Walk G t t from .refl]; omega
  let g : Obs I → ℝ := fun u => sg (u y)
  suffices ∀ S, E (part (force f t) S) g = E (part f S) g by
    have l (F : K I) : part F univ = law F := by funext; simp [part,law]
    simpa only [l,g,mean] using this univ
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases b : t ∈ S
    · obtain ⟨k,hk,m⟩ := exists_max_image S s ⟨t,b⟩
      have d : y ≠ k := by intro e; subst k; exact (not_lt_of_ge (m t b)) le
      have q (u : Obs I) (v : Bit) : g (Function.update u k v) = g u := by
        unfold g; rw [Function.update_of_ne d]
      rw [peel0 H (L.forceL t) hk m g q,peel0 H L hk m g q]
      exact ih _ (erase_ssubset hk)
    suffices part (force f t) S = part f S by rw [this]
    funext u
    apply prod_congr rfl
    intro k _
    by_cases d : k = t
    · simp [d,b]
    simp [tab,force,d]

end

/-!
## Propagation of the third moment

At d the quadratic term contributes a fourth moment. The product subtracted
by centering vanishes for vertices on opposite sides of the T-B separation.
Regression at other vertices propagates positivity to the outcome.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

variable {i j d : I} {v h : ℝ}
lemma triRot (f : K I) (x y z : I) : tri f x y z = tri f y z x := by
  unfold tri
  congr 1;funext;ring
lemma triSwap (f : K I) (x y z : I) : tri f x y z = tri f x z y := by
  unfold tri
  congr 1;funext;ring

lemma triStep (R : Ranked G r) (ei : i ∈ G d) (ej : j ∈ G d)
    (l : r x < r y) (m : r z < r y) :
    let f := pert G v h d i j
    tri f x z y = (∑ k ∈ G y, v * tri f x z k) +
      if y = d then h*(four f x i z j - c G (uni v) i j * co f x z) else 0 := by
  let f := pert G v h d i j
  have q : f y = fun u => (∑ k ∈ G y, v*sg (u k)) + h * delta G v d i j y u := rfl
  have L : Loc G f := pertL ei ej
  let g : Obs I → ℝ := fun u => sg (u x) * sg (u z)
  have a : tri f x z y = E (law f) (fun u => g u * f y u) := by
    apply regress R L
    intro k e u p
    rw [Function.update_of_ne (show x ≠ k by rintro rfl;omega),
      Function.update_of_ne (show z ≠ k by rintro rfl;omega)]
  have s : tri f x z y = (∑ k ∈ G y, v * tri f x z k) +
      h * (E (law f) fun u => g u * delta G v d i j y u) := by
    rw [a,q]
    simp only [E,tri,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm]
    congr 1
    · apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intros; unfold g;ring
    apply sum_congr rfl; intros;ring
  change tri f x z y = _
  rw [s]
  congr 1
  by_cases e : y = d
  · rw [ite_eq_left e]
    change _ = h*(four f x i z j - c G (uni v) i j * co f x z)
    congr 1
    unfold four co E
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro u _
    simp only [g,delta,e,ite_true]
    ring
  simp [e,delta,E]

omit [Fintype I] in
lemma Walk.leR (R : Ranked G r) (h : Walk G x y) : r x ≤ r y := by
  by_cases n : x = y
  · rw [n]
  exact (h.lt R n).le

omit [Fintype I] [DecidableEq I] in
lemma Fork.next (p : Fork G x y) (h : Walk G y z) : Fork G x z := by
  obtain ⟨w,a,b⟩ := p
  exact ⟨w,a,b.trans h⟩

lemma triGood (R : Ranked G r) (J : Function.Injective r)
    (ei : i ∈ G d) (ej : j ∈ G d) (hv : 0 < v) (hh : 0 < h)
    (tb : ¬Fork G t b) (nt : ¬Walk G d t) (nb : ¬Walk G d b)
    (bi : ¬Fork G b i) (tj : ¬Fork G t j) :
    let f := pert G v h d i j
    ∀ x z y, Walk G x t → Walk G z b →
    0 ≤ tri f x z y ∧
      (Fork G x i → Fork G z j → Walk G d y → 0 < tri f x z y) := by
  let f := pert G v h d i j
  let Q (x z y : I) := 0 ≤ tri f x z y ∧
    (Fork G x i → Fork G z j → Walk G d y → 0 < tri f x z y)
  suffices ∀ n x z y, r x + r z + r y < n → Walk G x t → Walk G z b → Q x z y by
    exact fun x z y => this _ x z y (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros;omega
  | succ n ih =>
    intro x z y hn xt zb
    have bx : ¬Fork G b x := fun q => tb (q.next xt).sym
    have tz : ¬Fork G t z := fun q => tb (q.next zb)
    have nx : x ≠ d := by rintro rfl; exact nt xt
    have nz : z ≠ d := by rintro rfl; exact nb zb
    have xz : x ≠ z := by rintro rfl; exact tb ⟨_,xt,zb⟩
    have no : ¬Fork G x z := fun q => bx (q.next zb).sym
    unfold Q
    by_cases a : x = y
    · subst y
      have e : tri f x z x = 0 := by
        rw [triSwap]
        simp only [tri,sq,one_mul]
        exact meanPert R ei ej z
      rw [e]
      exact ⟨le_rfl,fun _ _ w => (nt (w.trans xt)).elim⟩
    by_cases c' : z = y
    · subst y
      have e : tri f x z z = 0 := by
        simp only [tri,mul_assoc,sq,mul_one]
        exact meanPert R ei ej x
      rw [e]
      exact ⟨le_rfl,fun _ _ w => (nb (w.trans zb)).elim⟩
    by_cases top : r x < r y ∧ r z < r y
    · have e := triStep (v := v) (h := h) R ei ej top.1 top.2
      have co0 : co f x z = 0 := evenCo.trans (czero R J _ no)
      change tri f x z y = (∑ k ∈ G y, v * tri f x z k) +
        (if y = d then h*(four f x i z j - c G (uni v) i j * co f x z) else 0) at e
      rw [co0,mul_zero,sub_zero, show four f x i z j = four (lin G (uni v)) x i z j from evenFour z j] at e
      rw [e]
      have w := fourGood R J hv x i z j
      have aux (k : I) (g : k ∈ G y) : Q x z k :=
        ih _ _ _ (by have := R _ _ g;omega) xt zb
      have nn (k : I) (g : k ∈ G y) : 0 ≤ v * tri f x z k :=
        mul_nonneg hv.le (aux _ g).1
      have ne : 0 ≤ (if y = d then h*four (lin G (uni v)) x i z j else 0) := by
        split
        · exact mul_nonneg hh.le w.1
        exact le_rfl
      refine ⟨add_nonneg (sum_nonneg nn) ne,fun p q l => ?_⟩
      by_cases r' : y = d
      · rw [ite_eq_left r']
        exact add_pos_of_nonneg_of_pos (sum_nonneg nn) (mul_pos hh
          (w.2 t b ⟨p,.inl xt,bx,bi⟩ ⟨q,.inl zb,tz,tj⟩))
      obtain ⟨k,g,o⟩ := l.last (Ne.symm r')
      exact add_pos_of_pos_of_nonneg (sum_pos' nn ⟨k,g,mul_pos hv ((aux _ g).2 p q o)⟩) ne
    have ax := J.ne a
    have az := J.ne c'
    rcases lt_or_gt_of_ne (J.ne xz) with l|l
    · have yz : r y < r z := by omega
      have e := triStep (v := v) (h := h) R ei ej l yz
      dsimp only at e
      rw [ite_eq_right nz,add_zero] at e
      have s : tri f x z y = ∑ k ∈ G z, v * tri f x k y := by
        rw [triSwap]
        exact e.trans (sum_congr rfl (fun k _ => by rw [triSwap]))
      rw [s]
      have aux (k : I) (g : k ∈ G z) : Q x k y :=
        ih _ _ _ (by have := R _ _ g;omega) xt ((Walk.edge g).trans zb)
      have nn (k : I) (g : k ∈ G z) : 0 ≤ v * tri f x k y :=
        mul_nonneg hv.le (aux _ g).1
      refine ⟨sum_nonneg nn,fun p q w => sum_pos' nn ?_⟩
      have lt := lt_trans (R _ _ ej) (lt_of_le_of_lt (w.leR R) yz)
      obtain ⟨k,g,o⟩ := q.sym.last R (fun e => (ne_of_lt lt) (congrArg r e)) lt.le
      exact ⟨k,g,mul_pos hv ((aux _ g).2 p o.sym w)⟩
    have yx : r y < r x := by omega
    have e := triStep (v := v) (h := h) R ei ej l yx
    dsimp only at e
    rw [ite_eq_right nx,add_zero] at e
    have s : tri f x z y = ∑ k ∈ G x, v * tri f k z y := by
      rw [triRot]
      exact e.trans (sum_congr rfl (fun k _ => by rw [triRot f k]))
    rw [s]
    have aux (k : I) (g : k ∈ G x) : Q k z y :=
      ih _ _ _ (by have := R _ _ g;omega) ((Walk.edge g).trans xt) zb
    have nn (k : I) (g : k ∈ G x) : 0 ≤ v * tri f k z y :=
      mul_nonneg hv.le (aux _ g).1
    refine ⟨sum_nonneg nn,fun p q w => sum_pos' nn ?_⟩
    have lt := lt_trans (R _ _ ei) (lt_of_le_of_lt (w.leR R) yx)
    obtain ⟨k,g,o⟩ := p.sym.last R (fun e => (ne_of_lt lt) (congrArg r e)) lt.le
    exact ⟨k,g,mul_pos hv ((aux _ g).2 o.sym q w)⟩

end

/-!
## Finishing the disconnected case

If both T and B share ancestors with Y, descend in rank to a first common
meeting point d among the ancestors of Y. The two parent branches there
supply the perturbation. If A is also connected to both sides, the moment
equation gives a contradiction. The other cases give separations directly.
-/

noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {x y z t b a : I}

variable {r : I → ℕ} {f : K I}

omit [Fintype I] [DecidableEq I] in
lemma sideParent (k : Fork G t x) (h : ¬Walk G x t) : ∃ i ∈ G x, Fork G t i := by
  obtain ⟨w,u,v⟩ := k
  obtain ⟨i,e,q⟩ := v.last (by rintro rfl;exact h u)
  exact ⟨i,e,w,u,q⟩

omit [Fintype I] [DecidableEq I] in
lemma junction (R : Ranked G r) (tb : ¬Fork G t b) (p : Fork G t y) (q : Fork G b y) :
    ∃ d i j, i ∈ G d ∧ j ∈ G d ∧ Walk G d y ∧ ¬Walk G d t ∧ ¬Walk G d b ∧
      Fork G t i ∧ Fork G b j ∧ ¬Fork G b i ∧ ¬Fork G t j := by
  induction y using WellFounded.induction (measure r).wf with
  | h y ih =>
    by_cases c : ∃ k ∈ G y, Fork G t k ∧ Fork G b k
    · obtain ⟨k,e,u,v⟩ := c
      obtain ⟨d,i,j,a,b,l,w⟩ := ih k (R _ _ e) u v
      exact ⟨d,i,j,a,b,l.step e,w⟩
    have nt : ¬Walk G y t := fun h => tb (q.next h).sym
    have nb : ¬Walk G y b := fun h => tb (p.next h)
    obtain ⟨i,e,u⟩ := sideParent p nt
    obtain ⟨j,g,v⟩ := sideParent q nb
    exact ⟨y,i,j,e,g,.refl,nt,nb,u,v,fun o => c ⟨i,e,u,o⟩,fun o => c ⟨j,g,o,v⟩⟩

lemma collider (R : Ranked G r) (J : Function.Injective r)
    (T : Test G t b a y) (n : ¬Walk G t y) (tb : ¬Fork G t b)
    (p : Fork G t y) (q : Fork G b y) (u : Fork G t a) (w : Fork G b a) : False := by
  obtain ⟨d,i,j,ei,ej,dy,nt,nb,ti,bj,bi,tj⟩ := junction R tb p q
  obtain ⟨v,h,hv,hh,N⟩ := choosePert G d i j
  let f := pert G v h d i j
  have L : Loc G f := pertL ei ej
  have Z : ∀ x, mean f x = 0 := meanPert R ei ej
  have pos : 0 < tri f t b y :=
    (triGood R J ei ej hv hh tb nt nb bi tj t b y .refl .refl).2 ti bj dy
  have pt : 0 < co f t a := by
    rw [show co f t a = c G (uni v) t a from evenCo]
    exact (corrGood R J hv _ _).2 u
  have pb : 0 < co f a b := by
    rw [show co f a b = c G (uni v) a b from evenCo]
    exact (corrGood R J hv _ _).2 w.sym
  have z : co f t b = 0 := evenCo.trans (czero R J _ tb)
  have e := T f L N Z
  dsimp only at e
  rw [unforced R L n,Z,z,mul_zero,zero_mul,zero_add,sub_zero] at e
  exact (mul_pos (mul_pos pt pb) pos).ne e

lemma allCases (R : Ranked G r) (J : Function.Injective r)
    (T : Test G t b a y) (tb : t ≠ b) (ty : t ≠ y) (yb : y ≠ b)
    (ta : t ≠ a) (ba : b ≠ a) : Result G t b a y := by
  by_cases n : Walk G t y
  · exact causal R J T tb ty yb n
  by_cases h : Fork G t b
  · exact noEffect R J T tb ty yb ta ba n h
  have ot : t ∉ ancestors G {y} := fun w => n (ancOne w)
  by_cases u : Fork G t a
  · by_cases w : Fork G b a
    · by_cases p : Fork G t y
      · by_cases q : Fork G b y
        · exact (collider R J T n h p q u w).elim
        exact .inr (.inr (.inr (.inr ⟨ot,sep0 h,sep1aux
          (fun f => q (f.sub (cutSub _ _))) (fun f => h (f.sub (cutSub _ _)).sym)⟩)))
      exact .inl ⟨sep1aux (fun f => p (f.sub (cutSub _ _)))
        (fun f => h (f.sub (cutSub _ _))),sep0 (fun f => p (f.sub (cutSub _ _)))⟩
    exact .inr (.inr (.inr (.inl ⟨ot,.inr (sep0 w),.inl (sep0 h)⟩)))
  exact .inr (.inr (.inr (.inl ⟨ot,.inl (sep0 u),.inl (sep0 h)⟩)))

lemma ranking {n : ℕ} {H : Graph (Fin n)} (h : Acyclic H) :
    ∃ s : Fin n → ℕ, Ranked H s ∧ Function.Injective s := by
  obtain ⟨l,p⟩ := h
  let s := fun i : Fin n => l i * n + i.val
  have inc (i j : Fin n) (e : l i < l j) : s i < s j := by
    have w := Nat.mul_le_mul_right n (Nat.succ_le_of_lt e)
    rw [Nat.succ_mul] at w
    unfold s; omega
  refine ⟨s,fun i j e => inc j i (p _ _ e),?_⟩
  intro i j eq
  rcases lt_trichotomy (l i) (l j) with d|d|d
  · exact ((inc _ _ d).ne eq).elim
  · unfold s at eq
    rw [d] at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  exact ((inc _ _ d).ne eq.symm).elim

theorem necessary : Formula.Necessary F C := by
  intro n H h v j A
  obtain ⟨s,R,J⟩ := ranking h
  have k := allCases R J (testOf R j A)
    (j.ne (by decide)) (j.ne (by decide)) (j.ne (by decide))
    (j.ne (by decide)) (j.ne (by decide))
  simp only [C,Crit.Holds,Mut.graph,roleSet_nil,roleSet_cons,insert_empty_eq,
    bar_empty,under_empty]
  exact k

end

end IdTheory.Discovered.Shape45

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.C :=
  IdTheory.Discovered.Shape45.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape45.necessary

#print axioms IdTheory.Discovered.Shape45.necessary
