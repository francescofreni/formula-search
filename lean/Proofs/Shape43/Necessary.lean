import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape43

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G[under A])) ∧ (({Y} ⊥ {B} | {A, T} in G) ∨ (({A} ⊥ {B} | {T} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {A, B} in G))))) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B, T} in G) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({T} ⊥ {B} | {} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], [2]⟩ [1] [2] [0])) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [0] [2, 3]))))))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [0] [3] []))))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

/- Extension to copying tables. Mix every table with a small amount of
uniform noise. The change in each expression is bounded by a constant
times the noise level near zero, provided the denominators there are
nonzero. This gives the identity at zero from validity for positive models. -/
noncomputable section

-- A bound on the change from the value at zero.
def Reg (f : ℝ → ℝ) : Prop :=
  ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ ∀ x, 0 < x → x < d → |f x - f 0| ≤ c*x

namespace Reg
variable {f g : ℝ → ℝ}
theorem const (a : ℝ) : Reg (fun _ => a) := by
  refine ⟨1,1,one_pos,one_pos,fun x hx _ => ?_⟩
  simpa using hx.le

theorem param : Reg (fun x => x) := by
  refine ⟨1,1,one_pos,one_pos,fun x hx _ => ?_⟩
  simp [abs_of_pos hx]

theorem add (hf : Reg f) (hg : Reg g) : Reg (fun x => f x + g x) := by
  obtain ⟨d,c,hd,hc,H⟩ := hf
  obtain ⟨e,b,he,hb,J⟩ := hg
  refine ⟨min d e,c+b,lt_min hd he,add_pos hc hb,fun x hx h => ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (abs_add_le ..).trans (add_le_add (H x hx (lt_min_iff.mp h).1) (J x hx (lt_min_iff.mp h).2))

theorem mul (hf : Reg f) (hg : Reg g) : Reg (fun x => f x * g x) := by
  obtain ⟨d,c,hd,hc,H⟩ := hf
  obtain ⟨e,b,he,hb,J⟩ := hg
  refine ⟨min 1 (min d e), (|f 0| + c)*b + c*|g 0|,lt_min one_pos (lt_min hd he),
    add_pos_of_pos_of_nonneg (mul_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hc) hb)
      (mul_nonneg hc.le (abs_nonneg _)),fun x hx h => ?_⟩
  obtain ⟨hx1,h⟩ := lt_min_iff.mp h
  specialize H x hx (lt_min_iff.mp h).1
  specialize J x hx (lt_min_iff.mp h).2
  have hf : |f x| ≤ |f 0| + c := by
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0), mul_lt_mul_of_pos_left hx1 hc]
  rw [show f x*g x - f 0*g 0 = f x*(g x-g 0)+(f x-f 0)*g 0 by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hf J (abs_nonneg _) (add_nonneg (abs_nonneg _) hc.le))
    (mul_le_mul_of_nonneg_right H (abs_nonneg (g 0)))).trans_eq (by ring)

theorem inv (hf : Reg f) (hn : f 0 ≠ 0) : Reg (fun x => (f x)⁻¹) := by
  obtain ⟨d,c,hd,hc,H⟩ := hf
  have a := abs_pos.mpr hn
  have b : 0 < |f 0| / 2 := half_pos a
  refine ⟨min d (|f 0| / 2 / c), c / ((|f 0| / 2)*|f 0|), lt_min hd (div_pos b hc),
    div_pos hc (mul_pos b a),fun x hx h => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  specialize H x hx h1
  have low : |f 0| / 2 ≤ |f x| := by
    rw [abs_sub_comm] at H
    linarith [abs_sub_abs_le_abs_sub (f 0) (f x), (lt_div_iff₀ hc).mp h2]
  have u := lt_of_lt_of_le b low
  rw [inv_sub_inv (abs_pos.mp u) hn, abs_div, abs_mul, abs_sub_comm,
    div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg hc.le hx.le) H (mul_pos b a) (mul_le_mul_of_nonneg_right low a.le)

theorem div (hf : Reg f) (hg : Reg g) (hn : g 0 ≠ 0) : Reg (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hn)

theorem sum {α : Type} (s : Finset α) (f : ℝ → α → ℝ) (h : ∀ i, Reg (fun x => f x i)) :
    Reg (fun x => ∑ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {α : Type} (s : Finset α) (f : ℝ → α → ℝ) (h : ∀ i, Reg (fun x => f x i)) :
    Reg (fun x => ∏ i ∈ s, f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (hf : Reg f) (hg : Reg g) (he : ∀ x, 0 < x → x < 1 → f x = g x) : f 0 = g 0 := by
  obtain ⟨d,c,hd,hc,H⟩ := hf.add ((const (-1)).mul hg)
  by_contra ne
  let z := min (min d 1) (|f 0 - g 0| / c) / 2
  have hp := lt_min (lt_min hd one_pos) (div_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) hc)
  have hz : 0 < z := half_pos hp
  obtain ⟨h,hz'⟩ := lt_min_iff.mp (half_lt_self hp)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp h
  specialize H z hz h1
  simp only [he z hz h2, neg_one_mul, ← sub_eq_add_neg, sub_self, zero_sub, abs_neg] at H
  exact (not_lt.mpr H) (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hz')
end Reg

abbrev R := Fin 4
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {m : Fin n → ℕ}
abbrev Vec (m : Fin n → ℕ) := ∀ i, Fin (m i)
abbrev Tab (m : Fin n → ℕ) := ∀ i, Vec m → Fin (m i) → ℝ

def law (K : Tab m) (t : Fin n) (x : Vec m) (o : Bool) (z : Vec m) :=
  ∏ i, if o = true ∧ i = t then (if z i = x i then (1 : ℝ) else 0) else K i z (z i)

theorem law_do (M : Model G (fun i => Fin (m i))) (t : Fin n) (x : Vec m) :
    law M.cpt t x true = M.doJoint {t} x := by
  funext z
  unfold law Model.doJoint
  simp only [true_and, mem_singleton, forall_eq]
  rw [← mul_prod_erase _ _ (mem_univ t), ite_eq_left rfl, sdiff_singleton_eq_erase]
  split
  · rw [one_mul]
    exact prod_congr rfl (fun i hi => ite_eq_right (mem_erase.mp hi).1)
  · exact zero_mul _

theorem reg_marg (P : ℝ → Vec m → ℝ) (hP : ∀ z, Reg (fun u => P u z))
    (s : Finset (Fin n)) (x : Vec m) : Reg (fun u => marg (P u) s x) :=
  Reg.sum _ P hP

theorem weak_valid (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (K : Tab m)
    (hl : ∀ i z w, (∀ j ∈ G i, z j = w j) → K i z = K i w)
    (hp : ∀ i z v, 0 ≤ K i z v) (hn : ∀ i z, ∑ v, K i z v = 1)
    (x : Vec m)
    (hm : ∀ S ⊆ univ.image r, ∀ z, 0 < marg (law K (r 0) x false) S z) :
    (F.map r).eval (law K (r 0) x false) x = marg (law K (r 0) x true) {r 1} x := by
  let J : ℝ → Tab m := fun u i z v => (1 + (-1)*u)*K i z v + u*(m i : ℝ)⁻¹
  have cp (i : Fin n) : 0 < (m i : ℝ) := by exact_mod_cast (x i).isLt.trans_le' (Nat.zero_le _)
  have hj (i : Fin n) (z : Vec m) (v : Fin (m i)) : Reg (fun u => J u i z v) :=
    ((Reg.const 1).add ((Reg.const (-1)).mul Reg.param) |>.mul (Reg.const (K i z v))).add
      (Reg.param.mul (Reg.const _))
  have j0 : J 0 = K := by funext i z v; simp [J]
  let P := fun u => law (J u) (r 0) x false
  have hr (o : Bool) (z : Vec m) : Reg (fun u => law (J u) (r 0) x o z) := by
    unfold law
    apply Reg.prod
    intro i
    split <;> [apply Reg.const; exact hj i z (z i)]
  have rc (i : Fin n) (S : Finset (Fin n)) (hs : S ⊆ univ.image r) (z : Vec m) :
      Reg (fun u => cond (P u) {i} S z) := by
    apply (reg_marg P (hr false) _ _).div (reg_marg P (hr false) _ _)
    dsimp [P]
    rw [j0]
    exact (hm S hs z).ne'
  have rf : Reg (fun u => (F.map r).eval (P u) x) := by
    simp only [F, Formula.map, image_insert, image_singleton, image_empty,
      Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Reg.sum
    intro z
    apply Reg.mul (rc _ _ (by simp) _)
    apply Reg.mul (rc _ _ (by simp) _)
    apply Reg.sum
    intro w
    exact (rc _ _ (by simp) _).mul (rc _ _ (by intro i hi; simp at hi; rcases hi with rfl|rfl|rfl <;> simp) _)
  suffices (F.map r).eval (P 0) x = marg (law (J 0) (r 0) x true) {r 1} x by
    simpa only [P, j0] using this
  apply rf.eq (reg_marg _ (hr true) _ _)
  intro u hu hu'
  let M : Model G (fun i => Fin (m i)) := {
    cpt := J u
    local_ := by intro i z w e; simp only [J, hl i z w e]
    pos := fun i z v => add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (hp i z v)) (mul_pos hu (inv_pos.mpr (cp i)))
    norm := by
      intro i z
      simp only [J, sum_add_distrib, ← mul_sum, hn, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [mul_inv_cancel₀ (cp i).ne']
      ring }
  rw [show law (J u) (r 0) x true = _ from law_do M (r 0) x]
  exact hv m M x
end

/- A wire is a nonempty directed path with no internal role. D denotes
a wire from one role to another, U two wires from a common non-role.
An active role colors all paths arriving at it. The tag invariant extends
these colors to the ancestral moral graph, including co-parent edges. -/
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
| one {j} : i ∈ G j → Wire G r i j
| more {j k} : Wire G r i j → j ∉ Set.range r → j ∈ G k → Wire G r i k

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Wire G r (r a) (r b)
def U (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, i ∉ Set.range r ∧ Wire G r i (r a) ∧ Wire G r i (r b)

theorem Wire.pre {i j k : Fin n} (h : i ∈ G j) (hj : j ∉ Set.range r)
    (w : Wire G r j k) : Wire G r i k := by
  induction w with
  | one e => exact .more (.one h) hj e
  | more _ h e ih => exact .more ih h e

-- A certificate assigns a color to the incoming edges of each active role.
-- Outgoing edges have the same color unless the role is conditioned.
def cutG (G : Graph (Fin n)) (r : R → Fin n) (B L : Finset R) :=
  under (bar G (B.image r)) (L.image r)

variable {B L Z : Finset R} {A c : R → Bool}
def tag (H : Graph (Fin n)) (r : R → Fin n) (A : R → Bool) (i : Fin n) (a : R) :=
  A a = true ∧ (i = r a ∨ (i ∉ Set.range r ∧ Wire H r i (r a)))

theorem wire_cut {i : Fin n} {b : R} (h : Wire (cutG G r B L) r i (r b)) :
    Wire G r i (r b) ∧ b ∉ B ∧ i ∉ L.image r := by
  have e {u v : Fin n} (p : u ∈ cutG G r B L v) : u ∈ G v ∧ v ∉ B.image r ∧ u ∉ L.image r := by
    obtain ⟨p,q⟩ := mem_sdiff.mp p
    unfold bar at p
    split at p
    · simp at p
    · exact ⟨p,by assumption,q⟩
  suffices ∀ j, Wire (cutG G r B L) r i j → Wire G r i j ∧ j ∉ B.image r ∧ i ∉ L.image r by
    obtain ⟨u,v,w⟩ := this _ h
    exact ⟨u, fun hb => v (mem_image_of_mem _ hb), w⟩
  intro j w
  induction w with
  | one p => exact ⟨.one (e p).1,(e p).2⟩
  | more _ hj p ih => exact ⟨.more ih.1 hj (e p).1,(e p).2.1,ih.2.2⟩

def Down (G : Graph (Fin n)) (r : R → Fin n) (B L Z : Finset R) (A c : R → Bool) :=
  ∀ a b, D G r a b → A b = true → b ∉ B → a ∉ L →
    A a = true ∧ (a ∉ Z → c a = c b)
def Meet (G : Graph (Fin n)) (r : R → Fin n) (B : Finset R) (A c : R → Bool) :=
  ∀ a b, U G r a b → A a = true → A b = true → a ∉ B → b ∉ B → c a = c b

theorem up_tag (hd : Down G r B L Z A c) {i j : Fin n} {b : R}
    (p : i ∈ cutG G r B L j) (t : tag (cutG G r B L) r A j b) :
    ∃ a, tag (cutG G r B L) r A i a ∧ (i ∉ Z.image r → c a = c b) := by
  have w : Wire (cutG G r B L) r i (r b) := by
    rcases t.2 with e|⟨h,w⟩
    · rw [e] at p; exact .one p
    · exact w.pre p h
  by_cases hi : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := hi
    obtain ⟨v,u,l⟩ := wire_cut w
    obtain ⟨ha,hc⟩ := hd a b v t.1 u (fun e => l (mem_image_of_mem _ e))
    exact ⟨a,⟨ha,.inl rfl⟩,fun h => hc (fun e => h (mem_image_of_mem _ e))⟩
  · exact ⟨b,⟨t.1,.inr ⟨hi,w⟩⟩,fun _ => rfl⟩

theorem tag_anc (hd : Down G r B L Z A c) {S : Finset (Fin n)}
    (hs : ∀ i ∈ S, ∃ a, tag (cutG G r B L) r A i a) :
    ∀ i ∈ ancestors (cutG G r B L) S, ∃ a, tag (cutG G r B L) r A i a := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact hs
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h|h
    · exact ih _ h
    simp only [mem_filter] at h
    obtain ⟨j,hj,p⟩ := h.2
    obtain ⟨a,t⟩ := ih _ hj
    obtain ⟨b,t',_⟩ := up_tag hd p t
    exact ⟨b,t'⟩

theorem tag_color (hr : Function.Injective r) (hu : Meet G r B A c)
    {i : Fin n} {a b : R} (t : tag (cutG G r B L) r A i a)
    (s : tag (cutG G r B L) r A i b) : c a = c b := by
  rcases t with ⟨ha,e|⟨h,w⟩⟩ <;> rcases s with ⟨hb,f|⟨k,v⟩⟩
  · rw [hr (e.symm.trans f)]
  · exact (k ⟨_,e.symm⟩).elim
  · exact (h ⟨_,f.symm⟩).elim
  · exact hu a b ⟨i,h,(wire_cut w).1,(wire_cut v).1⟩ ha hb (wire_cut w).2.1 (wire_cut v).2.1

theorem sep_dir (hr : Function.Injective r) (hd : Down G r B L Z A c)
    (hu : Meet G r B A c) {x y : R} (hx : A x = true) (hy : A y = true)
    (hz : ∀ a ∈ Z, A a = true) (ne : c x ≠ c y) :
    DSepDir (cutG G r B L) {r x} {r y} (Z.image r) := by
  let H := cutG G r B L
  let S := ancestors H ({r x} ∪ {r y} ∪ Z.image r)
  have hs : ∀ i ∈ S, ∃ a, tag H r A i a := by
    apply tag_anc hd
    simp only [mem_union, mem_singleton, mem_image]
    rintro i ((rfl|rfl)|⟨a,h,rfl⟩)
    · exact ⟨x,hx,.inl rfl⟩
    · exact ⟨y,hy,.inl rfl⟩
    · exact ⟨a,hz _ h,.inl rfl⟩
  have pair {i j : Fin n} {a b : R} (ti : tag H r A i a) (tj : tag H r A j b)
      (ei : i ∉ Z.image r) (p : i ∈ H j) : c a = c b := by
    obtain ⟨d,td,ed⟩ := up_tag hd p tj
    exact (tag_color hr hu ti td).trans (ed ei)
  have inv (m : ℕ) : ∀ i ∈ (addNeighbours H S (Z.image r))^[m] ({r x} \ Z.image r),
      i ∉ Z.image r ∧ ∃ a, tag H r A i a ∧ c x = c a := by
    induction m with
    | zero =>
      intro i hi
      obtain ⟨h,e⟩ := mem_sdiff.mp hi
      obtain rfl := mem_singleton.mp h
      exact ⟨e,x,⟨hx,.inl rfl⟩,rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨ej,i,hi,_,js,p⟩ := h.2
      obtain ⟨ei,a,ti,ce⟩ := ih i hi
      obtain ⟨b,tj⟩ := hs j js
      refine ⟨ej,b,tj,ce.trans ?_⟩
      rcases p with p|p|⟨l,hl,pi,pj⟩
      · exact (pair tj ti ej p).symm
      · exact pair ti tj ei p
      · obtain ⟨d,td⟩ := hs l hl
        exact (pair ti td ei pi).trans (pair tj td ej pj).symm
  apply Finset.disjoint_left.mpr
  intro i hi e
  obtain ⟨_,a,ta,ca⟩ := inv (Fintype.card (Fin n)) i hi
  exact ne (ca.trans (tag_color hr hu ta (b := y) ⟨hy,.inl (mem_singleton.mp (mem_sdiff.mp e).1)⟩))

theorem sep (hr : Function.Injective r) (hd : Down G r B L Z A c)
    (hu : Meet G r B A c) {x y : R} (hx : A x = true) (hy : A y = true)
    (hz : ∀ a ∈ Z, A a = true) (ne : c x ≠ c y) :
    DSep (cutG G r B L) {r x} {r y} (Z.image r) :=
  ⟨sep_dir hr hd hu hx hy hz ne, sep_dir hr hd hu hy hx hz ne.symm⟩

theorem noAnc (hr : Function.Injective r) (hd : Down G r B L Z A c) {x y : R}
    (hx : A x = false) (hy : A y = true) :
    r x ∉ ancestors (cutG G r B L) {r y} := by
  intro h
  obtain ⟨a,ha,ea⟩ := tag_anc hd (S := {r y})
    (fun i hi => ⟨y,hy,.inl (mem_singleton.mp hi)⟩) _ h
  rcases ea with e|⟨e,_⟩
  · rw [← hr e, hx] at ha; contradiction
  · exact e ⟨x,rfl⟩
end

/- Binary experiments. Each role has its own signal, with k additional
independent fair signals. A parent bit equal to true halves the probability
of true. The functions test and target use the assignment t = y = true. -/
noncomputable section

abbrev Sig (k : ℕ) := R ⊕ Fin k
abbrev Pa (k : ℕ) := R → List (Sig k)
variable {k : ℕ}

def chance (v : Sig k → Bool) : List (Sig k) → ℚ
| [] => 1/2
| i :: l => if v i then chance v l / 2 else chance v l

def coin (p : Pa k) (i : Sig k) (v : Sig k → Bool) (b : Bool) : ℚ :=
  let q := chance v (Sum.elim p (fun _ => []) i)
  if b then q else 1 - q

def weight (p : Pa k) (o : Bool) (v : Sig k → Bool) : ℚ :=
  ∏ i, if o = true ∧ i = Sum.inl 0 then (if v i then 1 else 0) else coin p i v (v i)

abbrev Bits := R → Bool
def bits (t y a b : Bool) : Bits :=
  fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b

def dist (p : Pa k) (o : Bool) (v : Bits) : ℚ :=
  ∑ h : Fin k → Bool, weight p o (Sum.elim v h)

def both (f : Bool → ℚ) := f true + f false
abbrev Law4 := Bool → Bool → Bool → Bool → ℚ

def test (q : Law4) : ℚ :=
  let tab := fun t a b => both fun y => q t y a b
  let ta := fun t a => both fun b => tab t a b
  let t' := fun t => both fun a => ta t a
  let s := both t'
  both fun b => both fun a =>
    (ta true a / t' true) * (((both fun t => both fun a => tab t a b) / s) *
       both fun t => (t' t / s) * (q t true a b / tab t a b))

def target (q : Law4) : ℚ :=
  both fun t => both fun a => both fun b => q t true a b

def table (p : Pa k) (o : Bool) : Law4 :=
  fun t y a b => dist p o (bits t y a b)

def rows (t y a b : List (Sig k)) : Pa k :=
  fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b

theorem chance_bound (v : Sig k → Bool) (l : List (Sig k)) :
    0 < chance v l ∧ chance v l < 1 := by
  induction l with
  | nil => norm_num [chance]
  | cons i l ih => rw [chance]; split <;> constructor <;> linarith

theorem coin_pos (p : Pa k) (i : Sig k) (v : Sig k → Bool) (b : Bool) :
    0 < coin p i v b := by
  have h := chance_bound v (Sum.elim p (fun _ => []) i)
  cases b <;> simp [coin] <;> linarith

theorem coin_norm (p : Pa k) (i : Sig k) (v : Sig k → Bool) :
    ∑ b, (coin p i v b : ℝ) = 1 := by
  simp [coin]

theorem chance_congr (v w : Sig k → Bool) (l : List (Sig k))
    (h : ∀ i ∈ l, v i = w i) : chance v l = chance w l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [chance,chance,h i (by simp),ih (fun j hj => h _ (by simp [hj]))]

theorem weight_pos (p : Pa k) (v : Sig k → Bool) : 0 < weight p false v := by
  simp only [weight, Bool.false_eq_true, false_and, ite_false]
  exact Finset.prod_pos fun i _ => coin_pos ..

end

/- Realizing an experiment. A slot stores one signal at a node, so
different transmissions can overlap. A source samples the signal and
the other slots copy a parent. A role has just one slot. Induction on
the DAG ranking shows that all assignments of nonzero weight are packed
signal assignments, for either setting of the intervention flag. -/
noncomputable section

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {p : Pa k}

structure Net (G : Graph (Fin n)) (r : R → Fin n) (p : Pa k) where
  src : Sig k → Fin n
  base : ∀ a, src (.inl a) = r a
  hidden : ∀ a, src (.inr a) ∉ Set.range r
  feed : ∀ a, ∀ s ∈ p a, Wire G r (src s) (r a)
  inj : Function.Injective r

namespace Net
open scoped Classical
variable (N : Net G r p)

def has (i : Fin n) (s : Sig k) :=
  i = N.src s ∨ (i ∉ Set.range r ∧ Wire G r (N.src s) i)
abbrev Slot (i : Fin n) := {s // N.has i s}
def size (i : Fin n) := Fintype.card (N.Slot i → Bool)
def enc (i : Fin n) : (N.Slot i → Bool) ≃ Fin (N.size i) := Fintype.equivFin _
def read (i : Fin n) (v : Fin (N.size i)) := (N.enc i).symm v
def pack (v : Sig k → Bool) : Vec N.size := fun i => N.enc i (fun s => v s)
def origin (x : Vec N.size) (s : Sig k) : Bool :=
  N.read (N.src s) (x (N.src s)) ⟨s,.inl rfl⟩
def obs (x : Vec N.size) (a : R) := N.origin x (.inl a)
def port (a : R) : N.Slot (r a) := ⟨.inl a,.inl (N.base a).symm⟩

theorem port_only (a : R) (s : N.Slot (r a)) : s = N.port a := by
  rcases s with ⟨s,h⟩
  apply Subtype.ext
  rcases h with e|⟨e,_⟩
  · cases s with
    | inl b => rw [N.base] at e; exact congrArg Sum.inl (N.inj e).symm
    | inr b => exact (N.hidden b ⟨a,e⟩).elim
  · exact (e ⟨a,rfl⟩).elim

theorem read_pack (v : Sig k → Bool) (i : Fin n) (s : N.Slot i) :
    N.read i (N.pack v i) s = v s := by simp [read,pack]

theorem origin_pack (v : Sig k → Bool) : N.origin (N.pack v) = v := by
  funext s
  exact N.read_pack ..

def atRole (a : R) : Fin (N.size (r a)) ≃ Bool where
  toFun b := N.read (r a) b (N.port a)
  invFun b := N.enc (r a) (fun _ => b)
  left_inv b := by
    apply (N.enc (r a)).symm.injective
    rw [Equiv.symm_apply_apply]
    funext s
    rw [N.port_only a s]; rfl
  right_inv b := by simp [read]

theorem read_src (x : Vec N.size) (s : Sig k) (i : Fin n) (e : i = N.src s) :
    N.origin x s = N.read i (x i) ⟨s,.inl e⟩ := by subst i; rfl

theorem obs_eq (x : Vec N.size) (a : R) : N.obs x a = N.atRole a (x (r a)) := by
  exact N.read_src x (.inl a) _ (N.base a).symm

theorem access {i : Fin n} {s : Sig k} (w : Wire G r (N.src s) i) :
    ∃ j ∈ G i, N.has j s := by
  cases w with
  | one h => exact ⟨_,h,.inl rfl⟩
  | more w h e => exact ⟨_,e,.inr ⟨h,w⟩⟩

def input (i : Fin n) (x : Vec N.size) (s : Sig k) : Bool :=
  if h : ∃ j ∈ G i, N.has j s then
    N.read h.choose (x h.choose) ⟨s,h.choose_spec.2⟩
  else false

theorem input_pack (v : Sig k → Bool) {i : Fin n} {s : Sig k} (w : Wire G r (N.src s) i) :
    N.input i (N.pack v) s = v s := by
  rw [input, dite_eq_left (N.access w)]
  exact N.read_pack ..

def part (i : Fin n) (x : Vec N.size) (s : Sig k) (b : Bool) : ℝ :=
  if i = N.src s then (coin p s (N.input i x) b : ℝ)
  else if b = N.input i x s then 1 else 0

def kernel : Tab N.size :=
  fun i x v => ∏ s : N.Slot i, N.part i x s (N.read i v s)

theorem localK (i : Fin n) (x y : Vec N.size) (h : ∀ j ∈ G i, x j = y j) :
    N.kernel i x = N.kernel i y := by
  have e : N.input i x = N.input i y := by
    funext s
    unfold input
    split
    · rename_i t
      rw [h _ t.choose_spec.1]
    · rfl
  funext v
  simp only [kernel,part,e]

theorem nonneg (i : Fin n) (x : Vec N.size) (v : Fin (N.size i)) : 0 ≤ N.kernel i x v := by
  apply Finset.prod_nonneg
  intro s _
  unfold part
  split
  · exact_mod_cast (coin_pos ..).le
  · split <;> simp

theorem norm (i : Fin n) (x : Vec N.size) : ∑ v, N.kernel i x v = 1 := by
  rw [← (N.enc i).sum_comp]
  simp only [kernel,read,Equiv.symm_apply_apply]
  rw [← Fintype.prod_sum (fun (s : N.Slot i) b => N.part i x s b)]
  apply Finset.prod_eq_one
  intro s _
  unfold part
  by_cases e : i = N.src s
  · simp only [ite_eq_left e]; exact coin_norm ..
  · simp [e]


def start := N.pack (fun _ => true)
def joint := law N.kernel (r 0) N.start

theorem support (hG : Acyclic G) (o : Bool) (x : Vec N.size) (h : N.joint o x ≠ 0) :
    N.pack (N.origin x) = x := by
  obtain ⟨ρ,hρ⟩ := hG
  have aux : ∀ m : ℕ, ∀ i, ρ i = m → ∀ s : N.Slot i, N.origin x s = N.read i (x i) s := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro i hi s
      by_cases e : i = N.src s
      · exact N.read_src x s i e
      have u := s.property.resolve_left e
      have ne : N.kernel i x (x i) ≠ 0 := by
        intro hz
        apply h
        apply Finset.prod_eq_zero (mem_univ i)
        rw [ite_eq_right (fun a => u.1 ⟨0,a.2.symm⟩)]
        exact hz
      have eq : N.read i (x i) s = N.input i x s := by
        by_contra hh
        apply ne
        apply Finset.prod_eq_zero (mem_univ s)
        simp [part, e, hh]
      rw [eq, input, dite_eq_left (N.access u.2)]
      let a := N.access u.2
      exact ih _ (lt_of_lt_of_eq (hρ i _ a.choose_spec.1) hi) _ rfl ⟨s,a.choose_spec.2⟩
  funext i
  apply (N.enc i).symm.injective
  funext s
  exact (N.read_pack _ i s).trans (aux _ _ rfl s)

theorem coin_pack (v : Sig k → Bool) (s : Sig k) :
    coin p s (N.input (N.src s) (N.pack v)) (v s) = coin p s v (v s) := by
  unfold coin
  rw [chance_congr _ v _ (by
    cases s with
    | inr a => simp
    | inl a =>
      rw [N.base]
      intro j hj
      exact N.input_pack v (N.feed a j hj))]

theorem kernel_pack (i : Fin n) (v : Sig k → Bool) :
    N.kernel i (N.pack v) (N.pack v i) =
    ∏ s : Sig k, if i = N.src s then (coin p s v (v s) : ℝ) else 1 := by
  let f := fun s : Sig k => if i = N.src s then (coin p s v (v s) : ℝ) else 1
  have e : ∏ s : N.Slot i, f s = ∏ s, f s := by
    rw [← Fintype.prod_subtype_mul_prod_subtype (N.has i) f]
    have u : ∏ s : {s // ¬ N.has i s}, f s = 1 := by
      apply prod_eq_one
      exact fun s _ => ite_eq_right (fun e => s.property (.inl e))
    rw [u,mul_one]
  refine Eq.trans ?_ e
  apply prod_congr rfl
  intro s _
  rw [N.read_pack,part]
  dsimp [f]
  by_cases h : i = N.src s
  · simp only [ite_eq_left h]
    exact congrArg (fun q : ℚ => (q : ℝ))
      (show coin p s (N.input i (N.pack v)) (v s) = _ from by
        have eq := N.coin_pack v s
        exact (congrArg (fun j => coin p s (N.input j (N.pack v)) (v s)) h).trans eq)
  · simp only [ite_eq_right h, N.input_pack v (s.property.resolve_left h).2, ite_true]

def factor (o : Bool) (v : Sig k → Bool) (s : Sig k) : ℝ :=
  if o = true ∧ s = Sum.inl 0 then (if v s then 1 else 0) else (coin p s v (v s) : ℝ)

theorem joint_pack (o : Bool) (v : Sig k → Bool) :
    N.joint o (N.pack v) = (weight p o v : ℝ) := by
  have e : ∀ s, N.src s = r 0 ↔ s = Sum.inl 0 := by
    rintro (a|b)
    · simp [N.base,N.inj.eq_iff]
    · exact iff_of_false (fun h => N.hidden b ⟨0,h.symm⟩) (by simp)
  have j (i : Fin n) :
      (if o = true ∧ i = r 0 then (if N.pack v i = N.start i then (1:ℝ) else 0)
        else N.kernel i (N.pack v) (N.pack v i)) =
      ∏ s, if i = N.src s then factor (p := p) o v s else 1 := by
    split
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      simp only [eq_comm (a := r 0), e, Fintype.prod_ite_eq']
      have he : N.pack v (r 0) = N.start (r 0) ↔ v (.inl 0) = true := by
        rw [← (N.atRole 0).injective.eq_iff, ← N.obs_eq, ← N.obs_eq]
        simp only [start,obs,N.origin_pack]
      simp [factor,he]
    · rename_i h
      rw [N.kernel_pack]
      apply prod_congr rfl
      intro s _
      by_cases a : i = N.src s
      · have hn : ¬ (o = true ∧ s = Sum.inl 0) :=
          fun u => h ⟨u.1,a.trans ((e _).mpr u.2)⟩
        simp [factor,hn]
      · simp [a]
  unfold joint law
  rw [prod_congr rfl (fun i _ => j i), prod_comm, weight, Rat.cast_prod]
  apply prod_congr rfl
  intro s _
  rw [Fintype.prod_ite_eq' (N.src s) (fun _ => factor (p := p) o v s)]
  simp [factor,apply_ite Rat.cast]

end Net
end

/- Recover the role marginal by summing over the extra signals. Sum
out further roles and expand the nested sums to relate the validity
identity to the rational experiment. -/
noncomputable section

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {p : Pa k}

namespace Net
variable (N : Net G r p)
theorem positive (S : Finset (Fin n)) (hs : S ⊆ univ.image r) (z : Vec N.size) :
    0 < marg (N.joint false) S z := by
  apply sum_pos'
  · intro x _
    simp only [joint,law,Bool.false_eq_true,false_and,ite_false]
    exact prod_nonneg fun i _ => N.nonneg ..
  refine ⟨N.pack (N.origin z),?_,?_⟩
  · simp only [mem_filter,mem_univ,true_and]
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hs hi)
    apply (N.atRole a).injective
    rw [← N.obs_eq, ← N.obs_eq]
    simp [obs, N.origin_pack]
  · rw [N.joint_pack]
    exact_mod_cast weight_pos ..

theorem full (hG : Acyclic G) (o : Bool) (x : Vec N.size) :
    marg (N.joint o) (univ.image r) x = (dist p o (N.obs x) : ℝ) := by
  unfold marg dist
  rw [Rat.cast_sum]
  symm
  let f := fun h : Fin k → Bool => N.pack (Sum.elim (N.obs x) h)
  apply Finset.sum_of_injOn f
  · intro h _ h' _ eq
    have e := congrArg N.origin eq
    simp only [f,N.origin_pack] at e
    funext a
    exact congrFun e (.inr a)
  · intro h _
    simp only [Finset.mem_coe,mem_filter,mem_univ,true_and]
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    apply (N.atRole a).injective
    rw [← N.obs_eq, ← N.obs_eq]
    simp [obs, f, N.origin_pack]
  · intro z hz h
    by_contra hn
    apply h
    refine ⟨fun i => N.origin z (.inr i), mem_univ _,?_⟩
    have e : Sum.elim (N.obs x) (fun i => N.origin z (.inr i)) = N.origin z := by
      funext s
      cases s with
      | inr i => rfl
      | inl a =>
        change N.obs x a = N.obs z a
        simp only [mem_filter] at hz
        rw [N.obs_eq,N.obs_eq,hz.2 (r a) (mem_image_of_mem _ (mem_univ _))]
    dsimp [f]
    rw [e,N.support hG o z hn]
  · intro h _
    exact (N.joint_pack ..).symm

def put (x : Vec N.size) (a : R) (b : Bool) : Vec N.size :=
  Function.update x (r a) ((N.atRole a).symm b)

theorem get (x : Vec N.size) (a : R) (b : Bool) (j : R) :
    N.obs (N.put x a b) j = if j = a then b else N.obs x j := by
  rw [N.obs_eq, N.obs_eq]
  by_cases h : j = a
  · subst j; simp [put]
  · simp [put,Function.update_of_ne (N.inj.ne h),h]

theorem expand (o : Bool) {S : Finset (Fin n)} (x : Vec N.size) (a : R) (ha : r a ∉ S) :
    marg (N.joint o) S x =
      ∑ b, marg (N.joint o) (insert (r a) S) (N.put x a b) := by
  rw [← sum_marg_insert (N.joint o) ha x, ← (N.atRole a).symm.sum_comp]
  rfl

theorem all4 (hG : Acyclic G) (o : Bool) (x : Vec N.size) :
    marg (N.joint o) {r 1,r 0,r 2,r 3} x =
      (table p o (N.obs x 0) (N.obs x 1) (N.obs x 2) (N.obs x 3) : ℝ) := by
  have h : ({r 1,r 0,r 2,r 3} : Finset _) = univ.image r := by
    have e : (univ : Finset R) = {1,0,2,3} := by decide
    simp [e]
  have e : bits (N.obs x 0) (N.obs x 1) (N.obs x 2) (N.obs x 3) = N.obs x := by
    funext i
    rcases (show ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i with rfl|rfl|rfl|rfl <;> rfl
  rw [h,N.full hG,table,e]

def tab3 (q : Law4) (t a b : Bool) := both fun y => q t y a b
def tab2 (q : Law4) (t a : Bool) := both fun b => tab3 q t a b
def tab1 (q : Law4) (t : Bool) := both fun a => tab2 q t a
def tabB (q : Law4) (b : Bool) := both fun t => both fun a => tab3 q t a b

theorem m3 (hG : Acyclic G) (x : Vec N.size) :
    marg (N.joint false) {r 0,r 2,r 3} x =
      (tab3 (table p false) (N.obs x 0) (N.obs x 2) (N.obs x 3) : ℝ) := by
  rw [N.expand false x 1 (by simp [N.inj.eq_iff])]
  simp [N.all4 hG,N.get,tab3,both]

theorem m2 (hG : Acyclic G) (x : Vec N.size) :
    marg (N.joint false) {r 2,r 0} x =
      (tab2 (table p false) (N.obs x 0) (N.obs x 2) : ℝ) := by
  rw [N.expand false x 3 (by simp [N.inj.eq_iff])]
  have e : ({r 3,r 2,r 0} : Finset _) = {r 0,r 2,r 3} := by ext; simp; tauto
  simp [e,N.m3 hG,N.get,tab2,both]

theorem m1 (hG : Acyclic G) (x : Vec N.size) :
    marg (N.joint false) {r 0} x =
      (tab1 (table p false) (N.obs x 0) : ℝ) := by
  rw [N.expand false x 2 (by simp [N.inj.eq_iff])]
  simp [N.m2 hG,N.get,tab1,both]

theorem m0 (hG : Acyclic G) (x : Vec N.size) :
    marg (N.joint false) ∅ x = (both (tab1 (table p false)) : ℝ) := by
  rw [N.expand false x 0 (by simp)]
  simp [N.m1 hG,N.get,both]

theorem mB (hG : Acyclic G) (x : Vec N.size) :
    marg (N.joint false) {r 3} x =
      (tabB (table p false) (N.obs x 3) : ℝ) := by
  rw [N.expand false x 0 (by simp [N.inj.eq_iff])]
  have e : ({r 2,r 0,r 3} : Finset _) = {r 0,r 2,r 3} := by ext; simp; tauto
  simp only [N.expand false (S := {r 0,r 3}) _ 2 (by simp [N.inj.eq_iff])]
  simp [e,N.m3 hG,N.get,tabB,both]

theorem eff (hG : Acyclic G) :
    marg (N.joint true) {r 1} N.start = (target (table p true) : ℝ) := by
  rw [N.expand true _ 0 (by simp [N.inj.eq_iff])]
  simp only [N.expand true (S := {r 0,r 1}) _ 2 (by simp [N.inj.eq_iff])]
  simp only [N.expand true (S := {r 2,r 0,r 1}) _ 3 (by simp [N.inj.eq_iff])]
  have e : ({r 3,r 2,r 0,r 1} : Finset _) = {r 1,r 0,r 2,r 3} := by ext; simp; tauto
  have h : N.obs N.start 1 = true := by simp [obs,start,N.origin_pack]
  simp [e,N.all4 hG,N.get,h,target,both]

theorem one_sum (a : R) (x : Vec N.size) (f : Vec N.size → ℝ) :
    ∑ z ∈ off {r a} x, f z = ∑ b, f (N.put x a b) := by
  rw [show ({r a} : Finset _) = insert (r a) ∅ by rfl, sum_off_insert (notMem_empty _),
    off_empty,sum_singleton, ← (N.atRole a).symm.sum_comp]
  rfl

theorem two_sum (x : Vec N.size) (f : Vec N.size → ℝ) :
    ∑ z ∈ off {r 2,r 3} x, f z = ∑ b, ∑ a, f (N.put (N.put x 3 b) 2 a) := by
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset _) by simp [N.inj.eq_iff]),N.one_sum]
  apply sum_congr rfl
  intro b _
  rw [← (N.atRole 2).symm.sum_comp]
  rfl

theorem value (hG : Acyclic G) :
    (F.map r).eval (N.joint false) N.start = (test (table p false) : ℝ) := by
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,
    Formula.eval_mul,Formula.eval_sum,Formula.eval_prob, ← off.eq_def]
  rw [N.two_sum]
  simp only [N.one_sum,cond,singleton_union,union_empty,N.all4 hG,N.m3 hG,N.m2 hG,
    N.m1 hG,N.mB hG,N.m0 hG,N.get]
  have hs : ∀ i, N.obs N.start i = true := by intro i; simp [obs,start,N.origin_pack]
  simp [test,tabB,tab1,tab2,tab3,both,hs]

include N in
theorem check (hG : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    test (table p false) = target (table p true) := by
  have h := weak_valid hv N.kernel N.localK N.nonneg N.norm N.start N.positive
  apply Rat.cast_injective (α := ℝ)
  exact (N.value hG).symm.trans (h.trans (N.eff hG))
end Net
end

/- Obstructions to validity. For each pattern the numerical inequality
is checked by kernel reduction. The accompanying proof builds a network
from any witnesses for the stated wires and forks in the original DAG. -/
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
def OK (G : Graph (Fin n)) (r : R → Fin n) :=
  Formula.ValidAll G (F.map r) (r 0) (r 1)
theorem four : ∀ i : R, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

-- T → Y
def parents0 : Pa 0 := rows [] [.inl 0] [] []
theorem gap0 : test (table parents0 false) ≠ target (table parents0 true) := by decide +kernel
theorem avoid0 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hty : D G r 0 1) : False := by
  apply gap0
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents0,rows] at hs
    · rcases hs with rfl
      · exact hty

-- Y → T, A → T
def parents1 : Pa 0 := rows [.inl 1,.inl 2] [] [] []
theorem gap1 : test (table parents1 false) ≠ target (table parents1 true) := by decide +kernel
theorem avoid1 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hat : D G r 2 0) : False := by
  apply gap1
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents1,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyt
      · exact hat

-- Y → T, A ↔ T
def parents2 : Pa 1 := rows [.inl 1,.inr 0] [] [.inr 0] []
theorem gap2 : test (table parents2 false) ≠ target (table parents2 true) := by decide +kernel
theorem avoid2 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hAT : U G r 2 0) : False := by
  obtain ⟨z0,hz0,hAT0,hAT1⟩ := hAT
  apply gap2
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents2,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyt
      · exact hAT1
    · rcases hs with rfl
      · exact hAT0

-- T ↔ Y, A → T
def parents3 : Pa 1 := rows [.inr 0,.inl 2] [.inr 0] [] []
theorem gap3 : test (table parents3 false) ≠ target (table parents3 true) := by decide +kernel
theorem avoid3 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hTY : U G r 0 1) (hat : D G r 2 0) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  apply gap3
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents3,rows] at hs
    · rcases hs with rfl|rfl
      · exact hTY0
      · exact hat
    · rcases hs with rfl
      · exact hTY1

-- T ↔ Y, A ↔ T
def parents4 : Pa 2 := rows [.inr 0,.inr 1] [.inr 0] [.inr 1] []
theorem gap4 : test (table parents4 false) ≠ target (table parents4 true) := by decide +kernel
theorem avoid4 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hTY : U G r 0 1) (hAT : U G r 2 0) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  obtain ⟨z1,hz1,hAT0,hAT1⟩ := hAT
  apply gap4
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents4,rows] at hs
    · rcases hs with rfl|rfl
      · exact hTY0
      · exact hAT1
    · rcases hs with rfl
      · exact hTY1
    · rcases hs with rfl
      · exact hAT0

-- Y → T, A ↔ Y
def parents5 : Pa 1 := rows [.inl 1] [.inr 0] [.inr 0] []
theorem gap5 : test (table parents5 false) ≠ target (table parents5 true) := by decide +kernel
theorem avoid5 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hAY : U G r 2 1) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap5
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents5,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl
      · exact hAY0

-- Y → T, B → T
def parents6 : Pa 0 := rows [.inl 1,.inl 3] [] [] []
theorem gap6 : test (table parents6 false) ≠ target (table parents6 true) := by decide +kernel
theorem avoid6 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hbt : D G r 3 0) : False := by
  apply gap6
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents6,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyt
      · exact hbt

-- Y → T, B ↔ T
def parents7 : Pa 1 := rows [.inl 1,.inr 0] [] [] [.inr 0]
theorem gap7 : test (table parents7 false) ≠ target (table parents7 true) := by decide +kernel
theorem avoid7 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hBT : U G r 3 0) : False := by
  obtain ⟨z0,hz0,hBT0,hBT1⟩ := hBT
  apply gap7
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents7,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyt
      · exact hBT1
    · rcases hs with rfl
      · exact hBT0

-- T ↔ Y, B → T
def parents8 : Pa 1 := rows [.inr 0,.inl 3] [.inr 0] [] []
theorem gap8 : test (table parents8 false) ≠ target (table parents8 true) := by decide +kernel
theorem avoid8 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hTY : U G r 0 1) (hbt : D G r 3 0) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  apply gap8
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents8,rows] at hs
    · rcases hs with rfl|rfl
      · exact hTY0
      · exact hbt
    · rcases hs with rfl
      · exact hTY1

-- T ↔ Y, B ↔ T
def parents9 : Pa 2 := rows [.inr 0,.inr 1] [.inr 0] [] [.inr 1]
theorem gap9 : test (table parents9 false) ≠ target (table parents9 true) := by decide +kernel
theorem avoid9 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hTY : U G r 0 1) (hBT : U G r 3 0) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  obtain ⟨z1,hz1,hBT0,hBT1⟩ := hBT
  apply gap9
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents9,rows] at hs
    · rcases hs with rfl|rfl
      · exact hTY0
      · exact hBT1
    · rcases hs with rfl
      · exact hTY1
    · rcases hs with rfl
      · exact hBT0

-- Y → T, B ↔ Y
def parents10 : Pa 1 := rows [.inl 1] [.inr 0] [] [.inr 0]
theorem gap10 : test (table parents10 false) ≠ target (table parents10 true) := by decide +kernel
theorem avoid10 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyt : D G r 1 0) (hBY : U G r 3 1) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  apply gap10
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents10,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl
      · exact hBY0

-- Y → A, T → A
def parents11 : Pa 0 := rows [] [] [.inl 1,.inl 0] []
theorem gap11 : test (table parents11 false) ≠ target (table parents11 true) := by decide +kernel
theorem avoid11 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hta : D G r 0 2) : False := by
  apply gap11
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents11,rows] at hs
    · rcases hs with rfl|rfl
      · exact hya
      · exact hta

-- Y → A, A ↔ T
def parents12 : Pa 1 := rows [.inr 0] [] [.inl 1,.inr 0] []
theorem gap12 : test (table parents12 false) ≠ target (table parents12 true) := by decide +kernel
theorem avoid12 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hAT : U G r 2 0) : False := by
  obtain ⟨z0,hz0,hAT0,hAT1⟩ := hAT
  apply gap12
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents12,rows] at hs
    · rcases hs with rfl
      · exact hAT1
    · rcases hs with rfl|rfl
      · exact hya
      · exact hAT0

-- A ↔ Y, T → A
def parents13 : Pa 1 := rows [] [.inr 0] [.inr 0,.inl 0] []
theorem gap13 : test (table parents13 false) ≠ target (table parents13 true) := by decide +kernel
theorem avoid13 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hAY : U G r 2 1) (hta : D G r 0 2) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap13
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents13,rows] at hs
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl|rfl
      · exact hAY0
      · exact hta

-- A ↔ Y, A ↔ T
def parents14 : Pa 2 := rows [.inr 1] [.inr 0] [.inr 0,.inr 1] []
theorem gap14 : test (table parents14 false) ≠ target (table parents14 true) := by decide +kernel
theorem avoid14 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hAY : U G r 2 1) (hAT : U G r 2 0) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  obtain ⟨z1,hz1,hAT0,hAT1⟩ := hAT
  apply gap14
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents14,rows] at hs
    · rcases hs with rfl
      · exact hAT1
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl|rfl
      · exact hAY0
      · exact hAT0

-- Y → A, Y → T
def parents15 : Pa 0 := rows [.inl 1] [] [.inl 1] []
theorem gap15 : test (table parents15 false) ≠ target (table parents15 true) := by decide +kernel
theorem avoid15 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hyt : D G r 1 0) : False := by
  apply gap15
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents15,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hya

-- Y → A, T ↔ Y
def parents16 : Pa 1 := rows [.inr 0] [.inr 0] [.inl 1] []
theorem gap16 : test (table parents16 false) ≠ target (table parents16 true) := by decide +kernel
theorem avoid16 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hTY : U G r 0 1) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  apply gap16
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents16,rows] at hs
    · rcases hs with rfl
      · exact hTY0
    · rcases hs with rfl
      · exact hTY1
    · rcases hs with rfl
      · exact hya

-- A → Y, Y → T
def parents17 : Pa 0 := rows [.inl 1] [.inl 2] [] []
theorem gap17 : test (table parents17 false) ≠ target (table parents17 true) := by decide +kernel
theorem avoid17 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hyt : D G r 1 0) : False := by
  apply gap17
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents17,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hay

-- Y → A, B → A
def parents18 : Pa 0 := rows [] [] [.inl 1,.inl 3] []
theorem gap18 : test (table parents18 false) ≠ target (table parents18 true) := by decide +kernel
theorem avoid18 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hba : D G r 3 2) : False := by
  apply gap18
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents18,rows] at hs
    · rcases hs with rfl|rfl
      · exact hya
      · exact hba

-- Y → A, A ↔ B
def parents19 : Pa 1 := rows [] [] [.inl 1,.inr 0] [.inr 0]
theorem gap19 : test (table parents19 false) ≠ target (table parents19 true) := by decide +kernel
theorem avoid19 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hAB : U G r 2 3) : False := by
  obtain ⟨z0,hz0,hAB0,hAB1⟩ := hAB
  apply gap19
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents19,rows] at hs
    · rcases hs with rfl|rfl
      · exact hya
      · exact hAB0
    · rcases hs with rfl
      · exact hAB1

-- A ↔ Y, B → A
def parents20 : Pa 1 := rows [] [.inr 0] [.inr 0,.inl 3] []
theorem gap20 : test (table parents20 false) ≠ target (table parents20 true) := by decide +kernel
theorem avoid20 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hAY : U G r 2 1) (hba : D G r 3 2) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap20
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents20,rows] at hs
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl|rfl
      · exact hAY0
      · exact hba

-- A ↔ Y, A ↔ B
def parents21 : Pa 2 := rows [] [.inr 0] [.inr 0,.inr 1] [.inr 1]
theorem gap21 : test (table parents21 false) ≠ target (table parents21 true) := by decide +kernel
theorem avoid21 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hAY : U G r 2 1) (hAB : U G r 2 3) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  obtain ⟨z1,hz1,hAB0,hAB1⟩ := hAB
  apply gap21
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents21,rows] at hs
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl|rfl
      · exact hAY0
      · exact hAB0
    · rcases hs with rfl
      · exact hAB1

-- Y → A, Y → B
def parents22 : Pa 0 := rows [] [] [.inl 1] [.inl 1]
theorem gap22 : test (table parents22 false) ≠ target (table parents22 true) := by decide +kernel
theorem avoid22 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  apply gap22
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents22,rows] at hs
    · rcases hs with rfl
      · exact hya
    · rcases hs with rfl
      · exact hyb

-- Y → A, B ↔ Y
def parents23 : Pa 1 := rows [] [.inr 0] [.inl 1] [.inr 0]
theorem gap23 : test (table parents23 false) ≠ target (table parents23 true) := by decide +kernel
theorem avoid23 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hya : D G r 1 2) (hBY : U G r 3 1) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  apply gap23
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents23,rows] at hs
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl
      · exact hya
    · rcases hs with rfl
      · exact hBY0

-- A → Y, Y → B
def parents24 : Pa 0 := rows [] [.inl 2] [] [.inl 1]
theorem gap24 : test (table parents24 false) ≠ target (table parents24 true) := by decide +kernel
theorem avoid24 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hyb : D G r 1 3) : False := by
  apply gap24
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents24,rows] at hs
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hyb

-- Y → B, T → B
def parents25 : Pa 0 := rows [] [] [] [.inl 1,.inl 0]
theorem gap25 : test (table parents25 false) ≠ target (table parents25 true) := by decide +kernel
theorem avoid25 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (htb : D G r 0 3) : False := by
  apply gap25
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents25,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyb
      · exact htb

-- Y → B, B ↔ T
def parents26 : Pa 1 := rows [.inr 0] [] [] [.inl 1,.inr 0]
theorem gap26 : test (table parents26 false) ≠ target (table parents26 true) := by decide +kernel
theorem avoid26 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hBT : U G r 3 0) : False := by
  obtain ⟨z0,hz0,hBT0,hBT1⟩ := hBT
  apply gap26
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents26,rows] at hs
    · rcases hs with rfl
      · exact hBT1
    · rcases hs with rfl|rfl
      · exact hyb
      · exact hBT0

-- B ↔ Y, T → B
def parents27 : Pa 1 := rows [] [.inr 0] [] [.inr 0,.inl 0]
theorem gap27 : test (table parents27 false) ≠ target (table parents27 true) := by decide +kernel
theorem avoid27 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hBY : U G r 3 1) (htb : D G r 0 3) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  apply gap27
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents27,rows] at hs
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl|rfl
      · exact hBY0
      · exact htb

-- B ↔ Y, B ↔ T
def parents28 : Pa 2 := rows [.inr 1] [.inr 0] [] [.inr 0,.inr 1]
theorem gap28 : test (table parents28 false) ≠ target (table parents28 true) := by decide +kernel
theorem avoid28 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hBY : U G r 3 1) (hBT : U G r 3 0) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  obtain ⟨z1,hz1,hBT0,hBT1⟩ := hBT
  apply gap28
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents28,rows] at hs
    · rcases hs with rfl
      · exact hBT1
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl|rfl
      · exact hBY0
      · exact hBT0

-- Y → B, Y → T
def parents29 : Pa 0 := rows [.inl 1] [] [] [.inl 1]
theorem gap29 : test (table parents29 false) ≠ target (table parents29 true) := by decide +kernel
theorem avoid29 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hyt : D G r 1 0) : False := by
  apply gap29
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents29,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hyb

-- Y → B, T ↔ Y
def parents30 : Pa 1 := rows [.inr 0] [.inr 0] [] [.inl 1]
theorem gap30 : test (table parents30 false) ≠ target (table parents30 true) := by decide +kernel
theorem avoid30 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hTY : U G r 0 1) : False := by
  obtain ⟨z0,hz0,hTY0,hTY1⟩ := hTY
  apply gap30
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents30,rows] at hs
    · rcases hs with rfl
      · exact hTY0
    · rcases hs with rfl
      · exact hTY1
    · rcases hs with rfl
      · exact hyb

-- B → Y, Y → T
def parents31 : Pa 0 := rows [.inl 1] [.inl 3] [] []
theorem gap31 : test (table parents31 false) ≠ target (table parents31 true) := by decide +kernel
theorem avoid31 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hby : D G r 3 1) (hyt : D G r 1 0) : False := by
  apply gap31
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents31,rows] at hs
    · rcases hs with rfl
      · exact hyt
    · rcases hs with rfl
      · exact hby

-- Y → B, A → B
def parents32 : Pa 0 := rows [] [] [] [.inl 1,.inl 2]
theorem gap32 : test (table parents32 false) ≠ target (table parents32 true) := by decide +kernel
theorem avoid32 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hab : D G r 2 3) : False := by
  apply gap32
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents32,rows] at hs
    · rcases hs with rfl|rfl
      · exact hyb
      · exact hab

-- Y → B, A ↔ B
def parents33 : Pa 1 := rows [] [] [.inr 0] [.inl 1,.inr 0]
theorem gap33 : test (table parents33 false) ≠ target (table parents33 true) := by decide +kernel
theorem avoid33 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hAB : U G r 2 3) : False := by
  obtain ⟨z0,hz0,hAB0,hAB1⟩ := hAB
  apply gap33
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents33,rows] at hs
    · rcases hs with rfl
      · exact hAB0
    · rcases hs with rfl|rfl
      · exact hyb
      · exact hAB1

-- B ↔ Y, A → B
def parents34 : Pa 1 := rows [] [.inr 0] [] [.inr 0,.inl 2]
theorem gap34 : test (table parents34 false) ≠ target (table parents34 true) := by decide +kernel
theorem avoid34 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hBY : U G r 3 1) (hab : D G r 2 3) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  apply gap34
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents34,rows] at hs
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl|rfl
      · exact hBY0
      · exact hab

-- B ↔ Y, A ↔ B
def parents35 : Pa 2 := rows [] [.inr 0] [.inr 1] [.inr 0,.inr 1]
theorem gap35 : test (table parents35 false) ≠ target (table parents35 true) := by decide +kernel
theorem avoid35 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hBY : U G r 3 1) (hAB : U G r 2 3) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  obtain ⟨z1,hz1,hAB0,hAB1⟩ := hAB
  apply gap35
  refine Net.check ⟨Sum.elim r (fun j => if j = 0 then z0 else z1), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; simp only [Sum.elim_inr]; split <;> assumption
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents35,rows] at hs
    · rcases hs with rfl
      · exact hBY1
    · rcases hs with rfl
      · exact hAB0
    · rcases hs with rfl|rfl
      · exact hBY0
      · exact hAB1

-- Y → B, A ↔ Y
def parents36 : Pa 1 := rows [] [.inr 0] [.inr 0] [.inl 1]
theorem gap36 : test (table parents36 false) ≠ target (table parents36 true) := by decide +kernel
theorem avoid36 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hyb : D G r 1 3) (hAY : U G r 2 1) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap36
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents36,rows] at hs
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl
      · exact hAY0
    · rcases hs with rfl
      · exact hyb

-- B → Y, Y → A
def parents37 : Pa 0 := rows [] [.inl 3] [.inl 1] []
theorem gap37 : test (table parents37 false) ≠ target (table parents37 true) := by decide +kernel
theorem avoid37 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hby : D G r 3 1) (hya : D G r 1 2) : False := by
  apply gap37
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents37,rows] at hs
    · rcases hs with rfl
      · exact hby
    · rcases hs with rfl
      · exact hya

-- A → T, A → Y
def parents38 : Pa 0 := rows [.inl 2] [.inl 2] [] []
theorem gap38 : test (table parents38 false) ≠ target (table parents38 true) := by decide +kernel
theorem avoid38 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  apply gap38
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents38,rows] at hs
    · rcases hs with rfl
      · exact hat
    · rcases hs with rfl
      · exact hay

-- A → T, Y → A
def parents39 : Pa 0 := rows [.inl 2] [] [.inl 1] []
theorem gap39 : test (table parents39 false) ≠ target (table parents39 true) := by decide +kernel
theorem avoid39 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hat : D G r 2 0) (hya : D G r 1 2) : False := by
  apply gap39
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents39,rows] at hs
    · rcases hs with rfl
      · exact hat
    · rcases hs with rfl
      · exact hya

-- A → T, A ↔ Y
def parents40 : Pa 1 := rows [.inl 2] [.inr 0] [.inr 0] []
theorem gap40 : test (table parents40 false) ≠ target (table parents40 true) := by decide +kernel
theorem avoid40 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hat : D G r 2 0) (hAY : U G r 2 1) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap40
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents40,rows] at hs
    · rcases hs with rfl
      · exact hat
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl
      · exact hAY0

-- A → Y, A ↔ T
def parents41 : Pa 1 := rows [.inr 0] [.inl 2] [.inr 0] []
theorem gap41 : test (table parents41 false) ≠ target (table parents41 true) := by decide +kernel
theorem avoid41 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hAT : U G r 2 0) : False := by
  obtain ⟨z0,hz0,hAT0,hAT1⟩ := hAT
  apply gap41
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents41,rows] at hs
    · rcases hs with rfl
      · exact hAT1
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hAT0

-- T → B, B → Y
def parents42 : Pa 0 := rows [] [.inl 3] [] [.inl 0]
theorem gap42 : test (table parents42 false) ≠ target (table parents42 true) := by decide +kernel
theorem avoid42 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (htb : D G r 0 3) (hby : D G r 3 1) : False := by
  apply gap42
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents42,rows] at hs
    · rcases hs with rfl
      · exact hby
    · rcases hs with rfl
      · exact htb

-- A → B, B → T, A → Y
def parents43 : Pa 0 := rows [.inl 3] [.inl 2] [] [.inl 2]
theorem gap43 : test (table parents43 false) ≠ target (table parents43 true) := by decide +kernel
theorem avoid43 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hab : D G r 2 3) (hbt : D G r 3 0) (hay : D G r 2 1) : False := by
  apply gap43
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents43,rows] at hs
    · rcases hs with rfl
      · exact hbt
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hab

-- A → B, B → T, Y → A
def parents44 : Pa 0 := rows [.inl 3] [] [.inl 1] [.inl 2]
theorem gap44 : test (table parents44 false) ≠ target (table parents44 true) := by decide +kernel
theorem avoid44 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hab : D G r 2 3) (hbt : D G r 3 0) (hya : D G r 1 2) : False := by
  apply gap44
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents44,rows] at hs
    · rcases hs with rfl
      · exact hbt
    · rcases hs with rfl
      · exact hya
    · rcases hs with rfl
      · exact hab

-- A → B, B → T, A ↔ Y
def parents45 : Pa 1 := rows [.inl 3] [.inr 0] [.inr 0] [.inl 2]
theorem gap45 : test (table parents45 false) ≠ target (table parents45 true) := by decide +kernel
theorem avoid45 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hab : D G r 2 3) (hbt : D G r 3 0) (hAY : U G r 2 1) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap45
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents45,rows] at hs
    · rcases hs with rfl
      · exact hbt
    · rcases hs with rfl
      · exact hAY1
    · rcases hs with rfl
      · exact hAY0
    · rcases hs with rfl
      · exact hab

-- T → A, A → B, B → Y
def parents46 : Pa 0 := rows [] [.inl 3] [.inl 0] [.inl 2]
theorem gap46 : test (table parents46 false) ≠ target (table parents46 true) := by decide +kernel
theorem avoid46 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hta : D G r 0 2) (hab : D G r 2 3) (hby : D G r 3 1) : False := by
  apply gap46
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents46,rows] at hs
    · rcases hs with rfl
      · exact hby
    · rcases hs with rfl
      · exact hta
    · rcases hs with rfl
      · exact hab

-- B → A, A → Y, B → T
def parents47 : Pa 0 := rows [.inl 3] [.inl 2] [.inl 3] []
theorem gap47 : test (table parents47 false) ≠ target (table parents47 true) := by decide +kernel
theorem avoid47 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hba : D G r 3 2) (hay : D G r 2 1) (hbt : D G r 3 0) : False := by
  apply gap47
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents47,rows] at hs
    · rcases hs with rfl
      · exact hbt
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hba

-- B → A, A → Y, B ↔ T
def parents48 : Pa 1 := rows [.inr 0] [.inl 2] [.inl 3] [.inr 0]
theorem gap48 : test (table parents48 false) ≠ target (table parents48 true) := by decide +kernel
theorem avoid48 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hba : D G r 3 2) (hay : D G r 2 1) (hBT : U G r 3 0) : False := by
  obtain ⟨z0,hz0,hBT0,hBT1⟩ := hBT
  apply gap48
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents48,rows] at hs
    · rcases hs with rfl
      · exact hBT1
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hba
    · rcases hs with rfl
      · exact hBT0

-- A → Y, A ↔ B, B → T
def parents49 : Pa 1 := rows [.inl 3] [.inl 2] [.inr 0] [.inr 0]
theorem gap49 : test (table parents49 false) ≠ target (table parents49 true) := by decide +kernel
theorem avoid49 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hAB : U G r 2 3) (hbt : D G r 3 0) : False := by
  obtain ⟨z0,hz0,hAB0,hAB1⟩ := hAB
  apply gap49
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents49,rows] at hs
    · rcases hs with rfl
      · exact hbt
    · rcases hs with rfl
      · exact hay
    · rcases hs with rfl
      · exact hAB0
    · rcases hs with rfl
      · exact hAB1

-- A → Y, B → Y, A → B
def parents50 : Pa 0 := rows [] [.inl 2,.inl 3] [] [.inl 2]
theorem gap50 : test (table parents50 false) ≠ target (table parents50 true) := by decide +kernel
theorem avoid50 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hby : D G r 3 1) (hab : D G r 2 3) : False := by
  apply gap50
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents50,rows] at hs
    · rcases hs with rfl|rfl
      · exact hay
      · exact hby
    · rcases hs with rfl
      · exact hab

-- A → Y, B → Y, B → A
def parents51 : Pa 0 := rows [] [.inl 2,.inl 3] [.inl 3] []
theorem gap51 : test (table parents51 false) ≠ target (table parents51 true) := by decide +kernel
theorem avoid51 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hby : D G r 3 1) (hba : D G r 3 2) : False := by
  apply gap51
  refine Net.check ⟨Sum.elim r Fin.elim0, fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · intro j; exact Fin.elim0 j
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents51,rows] at hs
    · rcases hs with rfl|rfl
      · exact hay
      · exact hby
    · rcases hs with rfl
      · exact hba

-- A → Y, B → Y, A ↔ B
def parents52 : Pa 1 := rows [] [.inl 2,.inl 3] [.inr 0] [.inr 0]
theorem gap52 : test (table parents52 false) ≠ target (table parents52 true) := by decide +kernel
theorem avoid52 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hay : D G r 2 1) (hby : D G r 3 1) (hAB : U G r 2 3) : False := by
  obtain ⟨z0,hz0,hAB0,hAB1⟩ := hAB
  apply gap52
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents52,rows] at hs
    · rcases hs with rfl|rfl
      · exact hay
      · exact hby
    · rcases hs with rfl
      · exact hAB0
    · rcases hs with rfl
      · exact hAB1

-- A → B, B → Y, A ↔ Y
def parents53 : Pa 1 := rows [] [.inl 3,.inr 0] [.inr 0] [.inl 2]
theorem gap53 : test (table parents53 false) ≠ target (table parents53 true) := by decide +kernel
theorem avoid53 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hab : D G r 2 3) (hby : D G r 3 1) (hAY : U G r 2 1) : False := by
  obtain ⟨z0,hz0,hAY0,hAY1⟩ := hAY
  apply gap53
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents53,rows] at hs
    · rcases hs with rfl|rfl
      · exact hby
      · exact hAY1
    · rcases hs with rfl
      · exact hAY0
    · rcases hs with rfl
      · exact hab

-- B → A, A → Y, B ↔ Y
def parents54 : Pa 1 := rows [] [.inl 2,.inr 0] [.inl 3] [.inr 0]
theorem gap54 : test (table parents54 false) ≠ target (table parents54 true) := by decide +kernel
theorem avoid54 (hG : Acyclic G) (hr : Function.Injective r) (hv : OK G r)
    (hba : D G r 3 2) (hay : D G r 2 1) (hBY : U G r 3 1) : False := by
  obtain ⟨z0,hz0,hBY0,hBY1⟩ := hBY
  apply gap54
  refine Net.check ⟨Sum.elim r (fun _ => z0), fun _ => rfl, ?_, ?_, hr⟩ hG hv
  · exact fun _ => hz0
  · intro a s hs
    rcases four a with rfl|rfl|rfl|rfl <;> simp [parents54,rows] at hs
    · rcases hs with rfl|rfl
      · exact hay
      · exact hBY1
    · rcases hs with rfl
      · exact hba
    · rcases hs with rfl
      · exact hBY0

end

/- Sufficient conditions for a cut in the moral graph. Only the listed
absences are required. All remaining connections are unconstrained. -/
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable {d u : List (R × R)}

def NoD (G : Graph (Fin n)) (r : R → Fin n) (d : List (R × R)) :=
  ∀ e ∈ d, ¬ D G r e.1 e.2
def NoU (G : Graph (Fin n)) (r : R → Fin n) (u : List (R × R)) :=
  ∀ e ∈ u, ¬ U G r e.1 e.2

def color (t y a b : Bool) : R → Bool := bits t y a b

theorem down_of (nd : NoD G r d) (B L Z : Finset R) (A c : R → Bool)
    (h : ∀ a b : R, (a,b) ∉ d → A b = true → b ∉ B → a ∉ L →
      A a = true ∧ (a ∉ Z → c a = c b)) : Down G r B L Z A c :=
  fun a b w => h a b (fun he => nd _ he w)

theorem sep_of (hr : Function.Injective r) (nd : NoD G r d) (nu : NoU G r u)
    (x y : R) (L Z : Finset R) (A c : R → Bool)
    (h : ∀ a b : R, (a,b) ∉ d → A b = true → b ∉ (∅ : Finset R) → a ∉ L →
      A a = true ∧ (a ∉ Z → c a = c b))
    (k : ∀ a b : R, (a,b) ∉ u → (b,a) ∉ u → A a = true → A b = true → c a = c b)
    (init : A x = true ∧ A y = true ∧ (∀ a ∈ Z, A a = true) ∧ c x ≠ c y) :
    DSep (cutG G r ∅ L) {r x} {r y} (Z.image r) := by
  obtain ⟨hx,hy,hz,ne⟩ := init
  refine sep hr (down_of nd ∅ L Z A c h) ?_ hx hy hz ne
  intro a b e ha hb _ _
  apply k a b (fun f => nu _ f e) _ ha hb
  intro f
  obtain ⟨i,hi,p,q⟩ := e
  exact nu _ f ⟨i,hi,q,p⟩

theorem anc_of (hr : Function.Injective r) (nd : NoD G r d)
    (B : Finset R) (A : R → Bool)
    (h : ∀ a b : R, (a,b) ∉ d → A b = true → b ∉ B → A a = true)
    (init : A 0 = false ∧ A 1 = true) :
    r 0 ∉ ancestors (cutG G r B ∅) {r 1} := by
  apply noAnc hr (Z := ∅) (c := fun _ => false) _ init.1 init.2
  exact down_of nd _ _ _ _ _ fun a b e hb nb _ => ⟨h a b e hb nb,fun _ => rfl⟩
end

/- Color certificates for the two alternatives of C. The four flags in
each color vector are in T, Y, A, B order. The first vector indicates
activity and the second specifies the side of the cut. -/
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem pass0 (hr : Function.Injective r)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hay : ¬ D G r 2 1)
    (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,1),(3,1),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hay,hby,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true false false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass1 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hay : ¬ D G r 2 1)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,1),(0,3),(0,1),(1,2),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hay,htb,hty,hya,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,1),(3,0),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAY,hBT,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inl ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true false true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color false true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {3} (color true true true true) (color false true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass2 (hr : Function.Injective r)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hay : ¬ D G r 2 1)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,1),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hay,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inl ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true false true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {3} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass3 (hr : Function.Injective r)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hay : ¬ D G r 2 1)
    (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,1),(0,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hay,hta,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inl ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {3} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass4 (hr : Function.Injective r)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hBY : ¬ U G r 3 1)
    (hat : ¬ D G r 2 0)
    (hay : ¬ D G r 2 1)
    (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(2,1),(3,0),(3,1),(0,1),(1,2),(1,3)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hay,hbt,hby,hty,hya,hyb,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,0),(2,1),(3,0),(3,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAT,hAY,hBT,hBY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true false false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true true true true) (color false false true true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass5 (hr : Function.Injective r)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hBY : ¬ U G r 3 1)
    (hat : ¬ D G r 2 0)
    (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(3,0),(3,1),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hbt,hby,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,0),(2,1),(3,0),(3,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAT,hAY,hBT,hBY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass6 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(3,1),(0,2),(0,1),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hby,hta,hty,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true true true true) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true true true true) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass7 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(3,2),(3,0),(3,1),(0,2),(0,1),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hba,hbt,hby,hta,hty,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true true true false) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true true true false) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass8 (hr : Function.Injective r)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(3,2),(3,0),(3,1),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hba,hbt,hby,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,0),(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAT,hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true false) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass9 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(2,1),(3,0),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hAY,hBT,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inr ⟨?_, Or.inr ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color true true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {2,3} (color true true true true) (color false true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass10 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hay : ¬ D G r 2 1)
    (hbt : ¬ D G r 3 0)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(2,1),(3,0),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hay,hbt,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(2,1),(3,0)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hAY,hBT,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inr ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true false true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color true true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 0 3 ∅ ∅ (color true false false true) (color true false false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass11 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(3,0),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hbt,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(2,1),(3,0)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hAY,hBT,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inr ⟨?_, Or.inl ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color true true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 0 3 ∅ ∅ (color true false false true) (color true false false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass12 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(3,1),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hby,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass13 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(2,1),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hAY,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inr ?_,Or.inr ⟨?_, Or.inr ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 {2} {0} (color true true true true) (color true true false true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {2,3} (color true true true true) (color false true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass14 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBT : ¬ U G r 3 0)
    (hBY : ¬ U G r 3 1)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(3,2),(3,0),(3,1),(0,2),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hba,hbt,hby,hta,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,0),(3,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBT,hBY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true false) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 3 ∅ {2,0} (color true true true true) (color true true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass15 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBT : ¬ U G r 3 0)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(0,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hta,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,0),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBT,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inr ⟨?_, Or.inr ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {2,3} (color true true true true) (color false true true true)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass16 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBT : ¬ U G r 3 0)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0)
    (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(3,0),(0,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hbt,hta,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,0)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBT,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inr ⟨?_, Or.inl ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true false true false) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 0 3 ∅ ∅ (color true false false true) (color true false false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass17 (hr : Function.Injective r)
    (hAB : ¬ U G r 2 3)
    (hAT : ¬ U G r 2 0)
    (hBY : ¬ U G r 3 1)
    (hTY : ¬ U G r 0 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2)
    (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(3,2),(0,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hba,hta,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,3),(2,0),(3,1),(0,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAB,hAT,hBY,hTY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inl ⟨?_,?_,Or.inl ?_,Or.inr ⟨?_, Or.inr ?_⟩⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd {2} (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 {0} ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 0 ∅ ∅ (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 2 3 ∅ {0} (color true false true true) (color false false true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 0 ∅ {2,3} (color true true true true) (color false true true false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass18 (hr : Function.Injective r)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hBY : ¬ U G r 3 1)
    (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0)
    (hay : ¬ D G r 2 1)
    (hbt : ¬ D G r 3 0)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,3),(2,0),(2,1),(3,0),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hab,hat,hay,hbt,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,0),(2,1),(3,0),(3,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAT,hAY,hBT,hBY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inr ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true false true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 0 3 ∅ ∅ (color true false false true) (color true false false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pass19 (hr : Function.Injective r)
    (hAT : ¬ U G r 2 0)
    (hAY : ¬ U G r 2 1)
    (hBT : ¬ U G r 3 0)
    (hBY : ¬ U G r 3 1)
    (hat : ¬ D G r 2 0)
    (hay : ¬ D G r 2 1)
    (hbt : ¬ D G r 3 0)
    (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0)
    : C.Holds G r := by
  have nd : NoD G r [(2,0),(2,1),(3,0),(0,2),(0,3),(0,1),(1,2),(1,3),(1,0)] := by
    simp only [NoD,List.forall_mem_cons]
    exact ⟨hat,hay,hbt,hta,htb,hty,hya,hyb,hyt,List.forall_mem_nil _⟩
  have nu : NoU G r [(2,0),(2,1),(3,0),(3,1)] := by
    simp only [NoU,List.forall_mem_cons]
    exact ⟨hAT,hAY,hBT,hBY,List.forall_mem_nil _⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq]
  refine Or.inr ⟨?_,?_,Or.inr (Or.inr ?_)⟩
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      anc_of hr nd ∅ (color false true true true) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 1 2 ∅ {3,0} (color true true true true) (color true true false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · simpa only [cutG,image_empty,image_insert,image_singleton] using
      sep_of hr nd nu 0 3 ∅ ∅ (color true false true true) (color true false false false)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

end

/- Combine the obstruction lemmas and the cuts by propositional reasoning. -/
noncomputable section

-- Each case split asks whether a specific directed path or hidden fork exists.
-- The exclusions supply the missing connections needed by the color certificates.
theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  have n0 := avoid0 hG hr hv
  have n1 := avoid1 hG hr hv
  have n2 := avoid2 hG hr hv
  have n3 := avoid3 hG hr hv
  have n4 := avoid4 hG hr hv
  have n5 := avoid5 hG hr hv
  have n6 := avoid6 hG hr hv
  have n7 := avoid7 hG hr hv
  have n8 := avoid8 hG hr hv
  have n9 := avoid9 hG hr hv
  have n10 := avoid10 hG hr hv
  have n11 := avoid11 hG hr hv
  have n12 := avoid12 hG hr hv
  have n13 := avoid13 hG hr hv
  have n14 := avoid14 hG hr hv
  have n15 := avoid15 hG hr hv
  have n16 := avoid16 hG hr hv
  have n17 := avoid17 hG hr hv
  have n18 := avoid18 hG hr hv
  have n19 := avoid19 hG hr hv
  have n20 := avoid20 hG hr hv
  have n21 := avoid21 hG hr hv
  have n22 := avoid22 hG hr hv
  have n23 := avoid23 hG hr hv
  have n24 := avoid24 hG hr hv
  have n25 := avoid25 hG hr hv
  have n26 := avoid26 hG hr hv
  have n27 := avoid27 hG hr hv
  have n28 := avoid28 hG hr hv
  have n29 := avoid29 hG hr hv
  have n30 := avoid30 hG hr hv
  have n31 := avoid31 hG hr hv
  have n32 := avoid32 hG hr hv
  have n33 := avoid33 hG hr hv
  have n34 := avoid34 hG hr hv
  have n35 := avoid35 hG hr hv
  have n36 := avoid36 hG hr hv
  have n37 := avoid37 hG hr hv
  have n38 := avoid38 hG hr hv
  have n39 := avoid39 hG hr hv
  have n40 := avoid40 hG hr hv
  have n41 := avoid41 hG hr hv
  have n42 := avoid42 hG hr hv
  have n43 := avoid43 hG hr hv
  have n44 := avoid44 hG hr hv
  have n45 := avoid45 hG hr hv
  have n46 := avoid46 hG hr hv
  have n47 := avoid47 hG hr hv
  have n48 := avoid48 hG hr hv
  have n49 := avoid49 hG hr hv
  have n50 := avoid50 hG hr hv
  have n51 := avoid51 hG hr hv
  have n52 := avoid52 hG hr hv
  have n53 := avoid53 hG hr hv
  have n54 := avoid54 hG hr hv
  have s0 := pass0 (G := G) hr
  have s1 := pass1 (G := G) hr
  have s2 := pass2 (G := G) hr
  have s3 := pass3 (G := G) hr
  have s4 := pass4 (G := G) hr
  have s5 := pass5 (G := G) hr
  have s6 := pass6 (G := G) hr
  have s7 := pass7 (G := G) hr
  have s8 := pass8 (G := G) hr
  have s9 := pass9 (G := G) hr
  have s10 := pass10 (G := G) hr
  have s11 := pass11 (G := G) hr
  have s12 := pass12 (G := G) hr
  have s13 := pass13 (G := G) hr
  have s14 := pass14 (G := G) hr
  have s15 := pass15 (G := G) hr
  have s16 := pass16 (G := G) hr
  have s17 := pass17 (G := G) hr
  have s18 := pass18 (G := G) hr
  have s19 := pass19 (G := G) hr
  by_cases hya : D G r 1 2
  · by_cases hbt : D G r 3 0
    · exact s6 (fun hAB => n19 hya hAB) (fun hAT => n12 hya hAT) (fun hBY => n23 hya hBY)
        (fun hTY => n16 hya hTY) (fun hab => n44 hab hbt hya) (fun hat => n39 hat hya)
        (fun hba => n18 hya hba) (fun hby => n37 hby hya) (fun hta => n11 hya hta) (fun hty => n0 hty)
        (fun hyb => n22 hya hyb) (fun hyt => n15 hya hyt)
    · exact s7 (fun hAB => n19 hya hAB) (fun hAT => n12 hya hAT) (fun hBY => n23 hya hBY)
        (fun hTY => n16 hya hTY) (fun hat => n39 hat hya) (fun hba => n18 hya hba) hbt
        (fun hby => n37 hby hya) (fun hta => n11 hya hta) (fun hty => n0 hty) (fun hyb => n22 hya hyb)
        (fun hyt => n15 hya hyt)
  · by_cases hyt : D G r 1 0
    · exact s4 (fun hAT => n2 hyt hAT) (fun hAY => n5 hyt hAY) (fun hBT => n7 hyt hBT)
        (fun hBY => n10 hyt hBY) (fun hat => n1 hyt hat) (fun hay => n17 hay hyt) (fun hbt => n6 hyt hbt)
        (fun hby => n31 hby hyt) (fun hty => n0 hty) hya (fun hyb => n29 hyb hyt)
    · by_cases hay : D G r 2 1
      · by_cases hba : D G r 3 2
        · exact s5 (fun hAT => n41 hay hAT) (fun hAY => n20 hAY hba) (fun hBT => n48 hba hay hBT)
            (fun hBY => n54 hba hay hBY) (fun hat => n38 hat hay) (fun hbt => n47 hba hay hbt)
            (fun hby => n51 hay hby hba) (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
        · by_cases hab : D G r 2 3
          · by_cases hAY : U G r 2 1
            · by_cases hBT : U G r 3 0
              · exact s7 (fun hAB => n21 hAY hAB) (fun hAT => n41 hay hAT) (fun hBY => n34 hBY hab)
                  (fun hTY => n9 hTY hBT) (fun hat => n38 hat hay) hba (fun hbt => n43 hab hbt hay)
                  (fun hby => n50 hay hby hab) (fun hta => n13 hAY hta) (fun hty => n0 hty)
                  (fun hyb => n24 hay hyb) hyt
              · exact s14 (fun hAB => n21 hAY hAB) (fun hAT => n41 hay hAT) hBT (fun hBY => n34 hBY hab)
                  (fun hat => n38 hat hay) hba (fun hbt => n43 hab hbt hay) (fun hby => n50 hay hby hab)
                  (fun hta => n13 hAY hta) (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
            · by_cases hBT : U G r 3 0
              · exact s8 (fun hAT => n41 hay hAT) hAY (fun hBY => n34 hBY hab) (fun hTY => n9 hTY hBT)
                  (fun hat => n38 hat hay) hba (fun hbt => n43 hab hbt hay) (fun hby => n50 hay hby hab)
                  (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
              · exact s5 (fun hAT => n41 hay hAT) hAY hBT (fun hBY => n34 hBY hab) (fun hat => n38 hat hay)
                  (fun hbt => n43 hab hbt hay) (fun hby => n50 hay hby hab) (fun hty => n0 hty) hya
                  (fun hyb => n24 hay hyb) hyt
          · by_cases hAB : U G r 2 3
            · by_cases hBT : U G r 3 0
              · exact s8 (fun hAT => n41 hay hAT) (fun hAY => n21 hAY hAB) (fun hBY => n35 hBY hAB)
                  (fun hTY => n9 hTY hBT) (fun hat => n38 hat hay) hba (fun hbt => n49 hay hAB hbt)
                  (fun hby => n52 hay hby hAB) (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
              · exact s5 (fun hAT => n41 hay hAT) (fun hAY => n21 hAY hAB) hBT (fun hBY => n35 hBY hAB)
                  (fun hat => n38 hat hay) (fun hbt => n49 hay hAB hbt) (fun hby => n52 hay hby hAB)
                  (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
            · by_cases hTY : U G r 0 1
              · by_cases htb : D G r 0 3
                · by_cases hAY : U G r 2 1
                  · exact s14 hAB (fun hAT => n41 hay hAT) (fun hBT => n9 hTY hBT) (fun hBY => n27 hBY htb)
                      (fun hat => n38 hat hay) hba (fun hbt => n8 hTY hbt) (fun hby => n42 htb hby)
                      (fun hta => n13 hAY hta) (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
                  · exact s5 (fun hAT => n41 hay hAT) hAY (fun hBT => n9 hTY hBT) (fun hBY => n27 hBY htb)
                      (fun hat => n38 hat hay) (fun hbt => n8 hTY hbt) (fun hby => n42 htb hby)
                      (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
                · by_cases hAY : U G r 2 1
                  · exact s16 hAB (fun hAT => n41 hay hAT) (fun hBT => n9 hTY hBT) hab
                      (fun hat => n38 hat hay) hba (fun hbt => n8 hTY hbt) (fun hta => n13 hAY hta) htb
                      (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
                  · exact s11 hAB (fun hAT => n41 hay hAT) hAY (fun hBT => n9 hTY hBT) hab
                      (fun hat => n38 hat hay) hba (fun hbt => n8 hTY hbt) htb (fun hty => n0 hty) hya
                      (fun hyb => n24 hay hyb) hyt
              · by_cases hBY : U G r 3 1
                · by_cases hAY : U G r 2 1
                  · exact s15 hAB (fun hAT => n41 hay hAT) (fun hBT => n28 hBY hBT) hTY hab
                      (fun hat => n38 hat hay) hba (fun hta => n13 hAY hta) (fun htb => n27 hBY htb)
                      (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
                  · exact s9 hAB (fun hAT => n41 hay hAT) hAY (fun hBT => n28 hBY hBT) hTY hab
                      (fun hat => n38 hat hay) hba (fun htb => n27 hBY htb) (fun hty => n0 hty) hya
                      (fun hyb => n24 hay hyb) hyt
                · by_cases hAY : U G r 2 1
                  · by_cases hby : D G r 3 1
                    · exact s17 hAB (fun hAT => n41 hay hAT) hBY hTY hab (fun hat => n38 hat hay) hba
                        (fun hta => n13 hAY hta) (fun htb => n42 htb hby) (fun hty => n0 hty) hya
                        (fun hyb => n24 hay hyb) hyt
                    · exact s6 hAB (fun hAT => n41 hay hAT) hBY hTY hab (fun hat => n38 hat hay) hba hby
                        (fun hta => n13 hAY hta) (fun hty => n0 hty) (fun hyb => n24 hay hyb) hyt
                  · by_cases hby : D G r 3 1
                    · exact s13 hAB (fun hAT => n41 hay hAT) hAY hBY hTY hab (fun hat => n38 hat hay) hba
                        (fun htb => n42 htb hby) (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
                    · exact s12 hAB (fun hAT => n41 hay hAT) hAY hBY hTY hab (fun hat => n38 hat hay) hba
                        hby (fun hty => n0 hty) hya (fun hyb => n24 hay hyb) hyt
      · by_cases hAY : U G r 2 1
        · by_cases hTY : U G r 0 1
          · by_cases hBY : U G r 3 1
            · exact s16 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) (fun hBT => n9 hTY hBT)
                (fun hab => n34 hBY hab) (fun hat => n40 hat hAY) (fun hba => n20 hAY hba)
                (fun hbt => n8 hTY hbt) (fun hta => n13 hAY hta) (fun htb => n27 hBY htb)
                (fun hty => n0 hty) hya (fun hyb => n36 hyb hAY) hyt
            · by_cases hby : D G r 3 1
              · exact s16 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) (fun hBT => n9 hTY hBT)
                  (fun hab => n53 hab hby hAY) (fun hat => n40 hat hAY) (fun hba => n20 hAY hba)
                  (fun hbt => n8 hTY hbt) (fun hta => n13 hAY hta) (fun htb => n42 htb hby)
                  (fun hty => n0 hty) hya (fun hyb => n36 hyb hAY) hyt
              · exact s14 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) (fun hBT => n9 hTY hBT) hBY
                  (fun hat => n40 hat hAY) (fun hba => n20 hAY hba) (fun hbt => n8 hTY hbt) hby
                  (fun hta => n13 hAY hta) (fun hty => n0 hty) hya (fun hyb => n36 hyb hAY) hyt
          · by_cases hBY : U G r 3 1
            · exact s15 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) (fun hBT => n28 hBY hBT) hTY
                (fun hab => n34 hBY hab) (fun hat => n40 hat hAY) (fun hba => n20 hAY hba)
                (fun hta => n13 hAY hta) (fun htb => n27 hBY htb) (fun hty => n0 hty) hya
                (fun hyb => n36 hyb hAY) hyt
            · by_cases hab : D G r 2 3
              · exact s7 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) hBY hTY (fun hat => n40 hat hAY)
                  (fun hba => n20 hAY hba) (fun hbt => n45 hab hbt hAY) (fun hby => n53 hab hby hAY)
                  (fun hta => n13 hAY hta) (fun hty => n0 hty) (fun hyb => n36 hyb hAY) hyt
              · by_cases hby : D G r 3 1
                · exact s17 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) hBY hTY hab
                    (fun hat => n40 hat hAY) (fun hba => n20 hAY hba) (fun hta => n13 hAY hta)
                    (fun htb => n42 htb hby) (fun hty => n0 hty) hya (fun hyb => n36 hyb hAY) hyt
                · exact s6 (fun hAB => n21 hAY hAB) (fun hAT => n14 hAY hAT) hBY hTY hab
                    (fun hat => n40 hat hAY) (fun hba => n20 hAY hba) hby (fun hta => n13 hAY hta)
                    (fun hty => n0 hty) (fun hyb => n36 hyb hAY) hyt
        · by_cases hyb : D G r 1 3
          · exact s1 (fun hAB => n33 hyb hAB) hAY (fun hBT => n26 hyb hBT) (fun hTY => n30 hyb hTY)
              (fun hab => n32 hyb hab) hay (fun htb => n25 hyb htb) (fun hty => n0 hty) hya hyt
          · by_cases hBY : U G r 3 1
            · by_cases hTY : U G r 0 1
              · exact s10 (fun hAB => n35 hBY hAB) (fun hAT => n4 hTY hAT) hAY (fun hBT => n28 hBY hBT)
                  (fun hab => n34 hBY hab) (fun hat => n3 hTY hat) hay (fun hbt => n8 hTY hbt)
                  (fun htb => n27 hBY htb) (fun hty => n0 hty) hya hyb hyt
              · exact s1 (fun hAB => n35 hBY hAB) hAY (fun hBT => n28 hBY hBT) hTY (fun hab => n34 hBY hab)
                  hay (fun htb => n27 hBY htb) (fun hty => n0 hty) hya hyt
            · by_cases hTY : U G r 0 1
              · by_cases hby : D G r 3 1
                · by_cases hab : D G r 2 3
                  · exact s19 (fun hAT => n4 hTY hAT) hAY (fun hBT => n9 hTY hBT) hBY
                      (fun hat => n3 hTY hat) hay (fun hbt => n8 hTY hbt) (fun hta => n46 hta hab hby)
                      (fun htb => n42 htb hby) (fun hty => n0 hty) hya hyb hyt
                  · exact s18 (fun hAT => n4 hTY hAT) hAY (fun hBT => n9 hTY hBT) hBY hab
                      (fun hat => n3 hTY hat) hay (fun hbt => n8 hTY hbt) (fun htb => n42 htb hby)
                      (fun hty => n0 hty) hya hyb hyt
                · exact s4 (fun hAT => n4 hTY hAT) hAY (fun hBT => n9 hTY hBT) hBY (fun hat => n3 hTY hat)
                    hay (fun hbt => n8 hTY hbt) hby (fun hty => n0 hty) hya hyb
              · by_cases hby : D G r 3 1
                · by_cases hab : D G r 2 3
                  · exact s3 hAY hBY hTY hay (fun hta => n46 hta hab hby) (fun htb => n42 htb hby)
                      (fun hty => n0 hty) hya hyb hyt
                  · exact s2 hAY hBY hTY hab hay (fun htb => n42 htb hby) (fun hty => n0 hty) hya hyb hyt
                · exact s0 hAY hBY hTY hay hby (fun hty => n0 hty) hya hyb hyt
end


end IdTheory.Discovered.Shape43

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.C :=
  IdTheory.Discovered.Shape43.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape43.necessary

#print axioms IdTheory.Discovered.Shape43.necessary
