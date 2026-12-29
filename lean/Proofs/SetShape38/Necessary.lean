import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape38

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))) ∨ (({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], []⟩ [3] [0] []))) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

/-- When a variable `C` may be removed, from A: ({T} ⊥ {C} | {A} in G); from B: (({T} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]
-- SetShape03 supplies the finite-sum and adjustment lemmas used below.
-- In particular, adjustment forces a separation at a sink (via nullSep)
-- and a removal test at a terminal covariate (adjustLeaf).

open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
    (h : Disjoint A S) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ S) z = marg f S x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvS, hAS⟩ := disjoint_insert_left.mp h
    have hv' : v ∉ A ∪ S := by simp [hv, hvS]
    rw [sum_off_insert hv, insert_union]
    simp only [sum_marg_insert f hv']
    exact ih hAS

theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

theorem jointChain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [jointChain]
  exact sum_cond_set M hAY hAW x

theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
namespace Adjustment
open SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z L : Finset ι}

theorem ofSep (h : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ R,fun i hi he => hR (mem_sdiff.mpr ⟨hi,he⟩),
    fun j hj he u => disjoint_left.mp hd u (mem_sdiff.mpr ⟨hj,he⟩),?_⟩
  intro k hk i hi j hj a b
  have step (u) (hu : u ∈ insert k (G k)) (v) (hv : v ∈ insert k (G k))
      (hne : v ∉ Z) (hru : u ∈ R) : v ∈ R := by
    by_cases e : u = v
    · exact e ▸ hru
    rw [← hcl]
    have hs : insert k (G k) ⊆ A := insert_subset hk (paClosed G _ hk)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,u,hru,hs hu,hs hv,?_⟩)
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exfalso
      exact False.elim (by contradiction)
    · exact .inl hv
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_,hk,hu,hv⟩)
  exact ⟨step i hi j hj b,step j hj i hi a⟩

theorem ancMon (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,hjk⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,hij.trans hjk⟩

theorem paintSep (h : Painting G L X Y Z) (hs : ancestors G (X ∪ Y ∪ Z) ⊆ L) :
    DSep G X Y Z := by
  obtain ⟨P,x,y,k⟩ := h
  have h' : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,x,y,fun i hi => k i (hs hi)⟩
  refine ⟨paintedSep h',paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror h'

end
section
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z U : Finset ι}

theorem sepPart (h : DSep G X Y Z) (hu : U ⊆ Y) : DSep G X U Z := by
  obtain ⟨P,x,y,k⟩ := ofSep h
  refine paintSep (L := ancestors G (X ∪ Y ∪ Z))
    ⟨P,x,fun j hj => y _ (hu hj),k⟩ ?_
  exact ancMon ((union_subset_union (union_subset_union Subset.rfl hu) Subset.rfl).trans (ancSelf _ _))

theorem sepContract (hg : Acyclic G) {t b : ι} (ht : t ≠ b)
    (hb : b ∉ X) (hz : b ∉ Z)
    (he : DSep G {t} X (insert b Z))
    (hv : DSep G {t} {b} Z ∨ DSep G X {b} (Z ∪ {t})) :
    DSep G {t} X Z := by
  rcases hv with hv|hv
  · apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    let z := nil ι
    let D := {j} ∪ Z
    have hjb : b ≠ j := fun e => hb (e ▸ hj)
    have hd : b ∉ D := by simp [D,hjb,hz]
    have hd' : b ∉ {i} ∪ Z := by simp [Ne.symm ht,hz]
    have p (S : Finset ι) (x : ι → Fin 2) : 0 < marg M.joint S x :=
      marg_pos (fun w => (prod_pos fun k _ => M.pos k w (w k)).le) S
        (prod_pos fun k _ => M.pos k x (x k))
    have hc (w) : cond M.joint {i} (insert b D) w = cond M.joint {i} Z w := by
      have e := markov hg M (sepPart he (singleton_subset_iff.mpr hj)) w
      have a := markov hg M hv w
      rw [singleton_union] at a
      rw [singleton_union,insert_comm] at e
      rw [show D = insert j Z from singleton_union _ _,e,a]
    have h := cond_total M.joint hd ht z (fun _ => p _ _)
    simp only [hc,condEq M.joint hd',← sum_mul,sum_cond_one M.joint hd z (p D z),one_mul] at h
    unfold D at h
    rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,
      singleton_union,singleton_union] at h
    rw [cross,sub_eq_zero]
    exact h
  · obtain ⟨P,x,y,k⟩ := ofSep he.symm
    obtain ⟨Q,u,v,l⟩ := ofSep hv
    have e : X ∪ {b} ∪ (Z ∪ {t}) = X ∪ {t} ∪ insert b Z := by
      ext; simp; tauto
    rw [e] at l
    apply DSep.symm
    refine paintSep (L := ancestors G (X ∪ {t} ∪ insert b Z)) ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ ?_
    · intro i hi hz'
      by_cases h : i = t
      · subst i
        exact (y t (mem_singleton_self _) (by simp [ht,hz'])
          (x t hi (by simp [ht,hz']))).elim
      exact ⟨x _ hi (by simp [show i ≠ b by rintro rfl; contradiction,hz']),
        u _ hi (by simp [h,hz'])⟩
    · intro i hi hz' w
      obtain rfl := mem_singleton.mp hi
      exact y i (mem_singleton_self _) (by simp [ht,hz']) w.1
    · intro c hc i hi j hj ni nj
      have step (i) (hi : i ∈ insert c (G c)) (j) (hj : j ∈ insert c (G c))
          (a : i ∉ Z) (d : j ∉ Z) (w : P i ∧ Q i) : P j ∧ Q j := by
        have it : i ≠ t := by
          rintro rfl
          exact y i (mem_singleton_self _) (by simp [ht,a]) w.1
        have ib : i ≠ b := by
          rintro rfl
          exact v i (mem_singleton_self _) (by simp [it,a]) w.2
        have jt : j ≠ t := by
          rintro rfl
          exact y j (mem_singleton_self _) (by simp [ht,d])
            ((k c hc i hi j hj (by simp [ib,a]) (by simp [ht,d])).mp w.1)
        have qq := (l c hc i hi j hj (by simp [it,a]) (by simp [jt,d])).mp w.2
        have jb : j ≠ b := by
          rintro rfl
          exact v j (mem_singleton_self _) (by simp [jt,d]) qq
        exact ⟨(k c hc i hi j hj (by simp [ib,a]) (by simp [jb,d])).mp w.1,qq⟩
      exact ⟨step i hi j hj ni nj,step j hj i hi nj ni⟩
    · exact ancMon ((union_subset_union Subset.rfl (subset_insert _ _)).trans (ancSelf _ _))

end
namespace Relay
open Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

def Regular (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, Poly p ∧ Poly q ∧ ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 →
    q s ≠ 0 ∧ f s * q s = p s

variable {f g : ℝ → ℝ}
theorem polynomial (hp : Poly f) : Regular f :=
  ⟨_,_,hp,const 1,fun _ _ => by simp⟩

theorem ratio (hp : Poly f) (hq : Poly g) (h : ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 → g s ≠ 0) :
    Regular (fun s => f s / g s) :=
  ⟨_,_,hp,hq,fun s hs => ⟨h s hs,div_mul_cancel₀ _ (h s hs)⟩⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s + g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,(hp.mul hd).add (hr.mul hq),hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s * g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem sumRegular {κ : Type} (S : Finset κ) (p : κ → ℝ → ℝ)
    (h : ∀ i ∈ S, Regular (p i)) : Regular (fun s => ∑ i ∈ S, p i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact polynomial (const _)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Regular.atTwo (hf : Regular f) (hg : Poly g)
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = g s) : f 2 = g 2 := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  have e := (hp.sub (hg.mul hq)).zero infiniteLine (fun s hs =>
    sub_eq_zero.mpr (by rw [← he s hs.1 hs.2]; exact (u s (.inl hs)).2.symm)) 2
  exact mul_right_cancel₀ (u 2 (.inr rfl)).1 ((u 2 (.inr rfl)).2.trans (sub_eq_zero.mp e))


open Lines
theorem affine (a b : ℝ) : Poly (fun s => a+s*b) :=
  (const a).add ((show Poly (fun s => s) from ⟨1,fun r =>
    ⟨_,dc 0 1,fun _ => by ring⟩⟩).mul (const b))

end Relay
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

abbrev LawOn (G : Graph ι) (V : Type) [Fintype V] := Model G (fun _ => V)

structure Device (G : Graph ι) (L : Finset ι) (V : Type) [Fintype V] where
  law : LawOn G V
  mass : V → ℝ
  read : V → ℝ
  sq : ∀ u, read u * read u = 1
  positive : ∀ u, 0 < mass u
  total : ∑ u, mass u = 1
  balance : ∑ u, mass u * read u = 0
  blank : ∀ i ∉ L, ∀ z, law.cpt i z = mass
  only : ∀ i z w, (∀ j ∈ L, z j = w j) → law.cpt i z = law.cpt i w

noncomputable def base (G : Graph ι) (L : Finset ι) : Device G L (Fin 2) where
  law := fair G
  mass _ := 1/2
  read := bitSign
  sq := bitSign_sq
  positive _ := by norm_num
  total := by rw [Fin.sum_univ_two]; norm_num
  balance := by rw [Fin.sum_univ_two]; norm_num [bitSign]
  blank _ _ _ := rfl
  only _ _ _ _ := rfl

noncomputable def moment (M : LawOn G V) (Z : Finset ι) (x : ι → V)
    (f : (ι → V) → ℝ) := marg (fun w => M.joint w * f w) Z x

def Good (f : V → ℝ) := ∀ u, |f u| ≤ 1

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem goodRead (D : Device G L V) : Good D.read := by
  intro u
  have h := D.sq u
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

noncomputable def delta (M : LawOn G V) (Z : Finset ι) (i j : ι) (f g : V → ℝ)
    (x : ι → V) :=
  moment M Z x (fun w => f (w i)*g (w j)) * moment M Z x (fun _ => 1) -
  moment M Z x (fun w => f (w i)) * moment M Z x (fun w => g (w j))

def Link (G : Graph ι) (L Z : Finset ι) (i j : ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (D : Device G L V) (f g : V → ℝ), Good f ∧ Good g ∧
      ∀ x, 0 < delta D.law Z i j f g x

theorem reverse (h : Link G L Z i j) : Link G L Z j i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  refine ⟨V,F,E,H,D,g,f,hg,hf,fun x => ?_⟩
  have hx := u x
  unfold delta at hx ⊢
  simp only [mul_comm] at hx ⊢
  exact hx

def join (z : (ι → V) × (ι → W)) := fun i => (z.1 i,z.2 i)

def unzip (ι V W : Type) : ((ι → V) × (ι → W)) ≃ (ι → V × W) where
  toFun := join
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def tensor (M : LawOn G V) (N : LawOn G W) : LawOn G (V × W) where
  cpt i z u := M.cpt i (fun j => (z j).1) u.1 * N.cpt i (fun j => (z j).2) u.2
  local_ i z w h := by
    funext a
    rw [M.local_ i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        N.local_ i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]
  pos _ _ _ := mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm i z := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,N.norm i _,mul_one]; exact M.norm _ _

noncomputable def dual (D : Device G L V) (E : Device G L W) : Device G L (V × W) where
  law := tensor D.law E.law
  mass u := D.mass u.1 * E.mass u.2
  read u := D.read u.1
  sq _ := D.sq _
  positive _ := mul_pos (D.positive _) (E.positive _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,D.total,E.total]
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,← mul_sum,E.total,mul_one,D.balance]
  blank i hi z := by funext; simp [tensor,D.blank i hi,E.blank i hi]
  only i z w h := by
    funext a
    simp only [tensor]
    rw [D.only i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        E.only i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]

theorem tensorM (M : LawOn G V) (N : LawOn G W) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (tensor M N) Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment M Z (fun i => (x i).1) f * moment N Z (fun i => (x i).2) g := by
  unfold moment marg
  simp only [sum_filter]
  rw [← (unzip ι V W).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : (∀ i ∈ Z, unzip ι V W (z,w) i = x i) ↔
      (∀ i ∈ Z, z i = (x i).1) ∧ (∀ i ∈ Z, w i = (x i).2) := by
    rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]; simp [Prod.ext_iff,forall_and]
  simp only [e]
  rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun _i hi => e _ (hs hi)

theorem linkExtend (hs : L ⊆ X) (h : Link G L Z i j) : Link G X Z i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  exact ⟨V,F,E,H,{D with
    blank := fun k hk => D.blank k (fun e => hk (hs e))
    only := fun k z w h => D.only k z w (fun j hj => h _ (hs hj))},f,g,hf,hg,u⟩

theorem blankMoment (D : Device G L V) (hm : m ∉ L) (hn : m ∉ Z)
    (f : (ι → V) → ℝ) (hf : Reads L f) (x : ι → V) :
    moment D.law (insert m Z) x f = D.mass (x m) * moment D.law Z x f := by
  let P (w : ι → V) := D.law.joint w * f w
  have cv (w : ι → V) (a : V) :
      D.mass (x m) * P (Function.update w m a) = D.mass a * P (Function.update w m (x m)) := by
    have e (b : V) : P (Function.update w m b) = D.mass b *
        ((∏ k ∈ univ.erase m, D.law.cpt k w (w k)) * f w) := by
      have r (i) (hi : i ∈ L) : Function.update w m b i = w i :=
        Function.update_of_ne (fun e : i = m => hm (e ▸ hi)) _ _
      unfold P Model.joint
      rw [← mul_prod_erase _ _ (mem_univ m),D.blank m hm, Function.update_self, hf _ _ r,mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [D.only k _ _ r,Function.update_of_ne (ne_of_mem_erase hk)]
    rw [e,e,mul_left_comm]
  change marg P (insert m Z) x = D.mass (x m) * marg P Z x
  rw [← sum_marg_insert P hn x,mul_sum]
  have e (a : V) : D.mass (x m) * marg P (insert m Z) (Function.update x m a) =
      D.mass a * marg P (insert m Z) x := by
    rw [marg,marg,mul_sum,mul_sum]
    refine sum_nbij' (fun w => Function.update w m (x m)) (fun w => Function.update w m a)
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    · intro w hw
      rw [Function.update_idem,← (mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_eq_self]
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      simpa only [← h,Function.update_eq_self] using cv w a
  simp only [e,← sum_mul,D.total,one_mul]

def modify (D : Device G L V) (_hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) :
    Device G (insert m L) V where
  law := {
    cpt := fun i z u => if i = m then D.mass u * (1 + D.read u * f z) else D.law.cpt i z u
    local_ := by
      intro i z w e
      funext u
      by_cases hi : i = m
      · subst i; simp [hf z w e]
      · simp [hi,D.law.local_ i z w e]
    pos := by
      intro i z u
      split
      · have a := abs_lt.mp (show |D.read u * f z| < 1 by
          rw [abs_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (goodRead D u)) (hb z))
        exact mul_pos (D.positive _) (by linarith)
      · exact D.law.pos i z u
    norm := by
      intro i z
      by_cases hi : i = m
      · simp only [hi,ite_true,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,D.total,D.balance]
        ring
      · simp only [hi,ite_false]; exact D.law.norm _ _ }
  mass := D.mass
  read := D.read
  sq := D.sq
  positive := D.positive
  total := D.total
  balance := D.balance
  blank := by
    intro i hi z
    have a := not_or.mp (mt mem_insert.mpr hi)
    simp [a.1,D.blank i a.2 z]
  only := by
    intro i z w e
    have h : ∀ j ∈ L, z j = w j := fun j hj => e _ (mem_insert_of_mem hj)
    simp only [D.only i z w h,hf z w (fun j hj => h j (hp hj))]

omit [DecidableEq V] in
theorem modifyJoint (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) (w) :
    (modify D hm hp f hf hb).law.joint w = D.law.joint w * (1 + D.read (w m)*f w) := by
  unfold Model.joint
  rw [← mul_prod_erase _ _ (mem_univ m),← mul_prod_erase _ (fun i => D.law.cpt i w (w i)) (mem_univ m)]
  have e : ∀ k ∈ univ.erase m, (modify D hm hp f hf hb).law.cpt k w (w k) =
      D.law.cpt k w (w k) := fun k hk => by simp [modify,ne_of_mem_erase hk]
  rw [prod_congr rfl e,D.blank m hm]
  simp [modify]; ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1)

theorem modifyAt (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law (insert m Z) x (fun w => g (w m)*k w) =
      D.mass (x m) * g (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  have hu : Reads L (fun w => f w * k w) :=
    fun w z e => by dsimp only; rw [hf.mono hp w z e,hk w z e]
  rw [mul_comm (D.mass _),mul_assoc,mul_add (D.mass _),mul_left_comm (D.mass _) (D.read _),
    ← blankMoment D hm hz k hk x,← blankMoment D hm hz _ hu x]
  unfold moment marg
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  dsimp only
  rw [modifyJoint,(mem_filter.mp hw).2 _ (mem_insert_self _ _)]
  ring

theorem modifyFree (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law Z x (fun w => g (w m)*k w) =
      (∑ u, D.mass u*g u) * moment D.law Z x k +
      (∑ u, D.mass u*g u*D.read u) * moment D.law Z x (fun w => f w*k w) := by
  have e (u : V) (a : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) a = moment D.law Z x a := by
    apply marg_congr
    intro i hi
    exact Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  conv_lhs => rw [moment,← sum_marg_insert _ hz]
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← moment,modifyAt D hm hp f hf hb hz k hk,Function.update_self,e,e]
  ring

theorem freeSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law Z x k = moment D.law Z x k ∧
    moment (modify D hm hp f hf hb).law Z x (fun w => D.read (w m)*k w) =
      moment D.law Z x (fun w => f w*k w) := by
  constructor
  · simpa only [mul_one,one_mul,D.balance,D.total,zero_mul,add_zero] using
      modifyFree D hm hp f hf hb hz k hk x (fun _ => 1)
  · simpa only [mul_assoc,D.sq,D.balance,mul_one,D.total,zero_mul,one_mul,zero_add] using
      modifyFree D hm hp f hf hb hz k hk x D.read

theorem atSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law (insert m Z) x k =
      D.mass (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  simpa only [mul_one,one_mul] using modifyAt D hm hp f hf hb hz k hk x (fun _ => 1)

theorem selfLink (G : Graph ι) (Z L : Finset ι) (hn : m ∉ Z) : Link G L Z m m := by
  let B := base G (∅ : Finset ι)
  refine linkExtend (empty_subset L) ⟨_,inferInstance,inferInstance,inferInstance,
    B,B.read,B.read,goodRead B,goodRead B,fun x => ?_⟩
  have h : moment B.law Z x (fun w => B.read (w m)) = 0 := by
    rw [moment,← sum_marg_insert _ hn]
    have e (u : Fin 2) :
        marg (fun w => B.law.joint w * B.read (w m)) (insert m Z) (Function.update x m u) =
          B.mass u * B.read u * moment B.law Z x (fun _ => 1) := by
      have q := blankMoment B (notMem_empty m) hn (fun _ => 1) (fun _ _ _ => rfl) (Function.update x m u)
      have a : moment B.law Z (Function.update x m u) (fun _ => 1) = moment B.law Z x (fun _ => 1) :=
        marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)
      rw [a,Function.update_self] at q
      rw [mul_right_comm,← q,moment,marg,marg,sum_mul]
      exact sum_congr rfl fun w hw => by
        rw [(mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_self,mul_one]
    simp only [e,← sum_mul,B.balance,zero_mul]
  have hm : moment B.law Z x (fun _ => 1) ≠ 0 := by
    simpa only [moment,mul_one] using massPos B.law Z x
  simp only [delta,B.sq,h,mul_zero,sub_zero]
  exact mul_self_pos.mpr hm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readsOne : Reads L (fun _ : ι → V => 1) := fun _ _ _ => rfl

theorem propagate (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (hi : i ∈ L) (hq : q ∈ G m)
    (h : Link G L Z q i) : Link G (insert m L) Z m i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  let k (w : ι → V) := f (w q) / 2
  have kr : Reads (G m) k := fun z w e => by simp [k,e q hq]
  have kb (w) : |k w| < 1 := by
    simp only [k,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf (w q)]
  let R := modify D hm hp k kr kb
  refine ⟨V,F,E,H,R,D.read,g,goodRead D,hg,fun x => ?_⟩
  obtain ⟨e1,e2⟩ := freeSimple D hm hp k kr kb hz _ (readsOne) x
  obtain ⟨e3,e4⟩ := freeSimple D hm hp k kr kb hz _ (readLocal hi g) x
  simp only [mul_one] at e2
  have h1 : moment D.law Z x k = moment D.law Z x (fun w => f (w q)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  have h2 : moment D.law Z x (fun w => k w * g (w i)) =
      moment D.law Z x (fun w => f (w q)*g (w i)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  rw [delta,e4,e1,e2,e3,h1,h2]
  have a := u x
  unfold delta at a
  linarith only [a]

theorem subtractM (D : Device G L V) (E : Device G L W) (f a : (ι → V) → ℝ)
    (g b : (ι → W) → ℝ) (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    moment (dual D E).law Z x (fun w =>
      ((f (fun i => (w i).1)-g (fun i => (w i).2))/4) *
        (a (fun i => (w i).1)*b (fun i => (w i).2))) =
      (moment D.law Z l (fun w => f w*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g w*b w))/4 := by
  dsimp only
  rw [← tensorM,← tensorM]
  unfold moment marg
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [dual]
  ring

noncomputable def opp (f : V → ℝ) (g : W → ℝ) (p q : ι) (w : ι → V × W) : ℝ :=
  (f (w p).1 - g (w q).2)/4

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem oppBound {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (w : ι → V × W) : |opp f g p q w| < 1 := by
  unfold opp
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp (hf (w p).1),abs_le.mp (hg (w q).2)]

theorem oppMoment (D : Device G L V) (E : Device G L W) (hm : m ∉ L)
    (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m) (pq : q ∈ G m)
    {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (a : (ι → V) → ℝ) (b : (ι → W) → ℝ) (ha : Reads L a) (hb : Reads L b)
    (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    let T := modify (dual D E) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
    moment T.law (insert m Z) x (fun w => a (fun i => (w i).1)*b (fun i => (w i).2)) =
      (dual D E).mass (x m) * (moment D.law Z l a * moment E.law Z r b +
      (dual D E).read (x m) * ((moment D.law Z l (fun w => f (w p)*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g (w q)*b w))/4)) := by
  dsimp only
  have e : Reads L (fun w : ι → V × W => a (fun i => (w i).1)*b (fun i => (w i).2)) :=
    fun z w h => congrArg₂ (· * ·) (ha _ _ (fun i hi => by rw [h i hi]))
      (hb _ _ (fun i hi => by rw [h i hi]))
  rw [atSimple _ _ _ _ _ _ hz _ e x,← subtractM D E (fun w => f (w p)) a (fun w => g (w q)) b x]
  exact congrArg (fun u => (dual D E).mass (x m) * (u + _)) (tensorM D.law E.law x a b)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem posCross {a b c d e f g h u v : ℝ} (hs : v*v = 1) (hu : 0 < u)
    (h1 : 0 < a*d-c*b) (h2 : 0 < e*h-g*f) :
    0 < u * (b*f + v*((a*f-b*e)/4)) * (u*(d*h+v*((c*h-d*g)/4))) -
      u * (b*h + v*((a*h-b*g)/4)) * (u*(d*f+v*((c*f-d*e)/4))) := by
  have l : 0 < (v*v)*u*u*(a*d-c*b)*(e*h-g*f)/16 := by
    rw [hs]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos one_pos hu) hu) h1) h2) (by norm_num)
  convert l using 1
  ring

set_option maxHeartbeats 150000 in
theorem collide (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m)
    (pq : q ∈ G m) (hi : i ∈ L) (hj : j ∈ L)
    (h1 : Link G L Z p i) (h2 : Link G L Z q j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,DV,H,D,f,a,hf,ha,u⟩ := h1
  obtain ⟨W,E,DW,I,K,g,b,hg,hb,w⟩ := h2
  let T := modify (dual D K) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
  refine ⟨V × W,inferInstance,inferInstance,inferInstance,T,fun x => a x.1,fun x => b x.2,
    fun x => ha _,fun x => hb _,fun x => ?_⟩
  have e := oppMoment D K hm hz hp pp pq hf hg
  have e1 := e _ _ (readLocal hi a) (readLocal hj b) x
  have e2 := e _ _ (readLocal hi a) readsOne x
  have e3 := e _ _ readsOne (readLocal hj b) x
  have e4 := e _ _ readsOne readsOne x
  simp only [one_mul,mul_one] at e1 e2 e3 e4
  dsimp only [delta,T]
  rw [e1,e4,e2,e3]
  exact posCross ((dual D K).sq (x m)) ((dual D K).positive (x m)) (u (fun i => (x i).1)) (w (fun i => (x i).2))

theorem retain (hm : m ∉ L) (hz : m ∉ Z) (hi : i ∈ L) (hj : j ∈ L)
    (h : Link G L Z i j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  apply linkExtend (subset_insert _ _)
  refine ⟨V,F,E,H,D,f,g,hf,hg,fun x => ?_⟩
  have e := blankMoment D hm hz
  rw [delta,e _ (readsMul (readLocal hi f) (readLocal hj g)),e _ readsOne,
    e _ (readLocal hi f),e _ (readLocal hj g)]
  convert mul_pos (mul_pos (D.positive (x m)) (D.positive (x m))) (u x) using 1
  unfold delta
  ring

def Apart (G : Graph ι) (L X Y Z : Finset ι) :=
  ∀ i ∈ X, ∀ j ∈ Y, ¬ Link G L Z i j

theorem turnApart (h : Apart G L X Y Z) : Apart G L Y X Z :=
  fun _i hi _j hj u => h _ hj _ hi (reverse u)

theorem eraseLeft (ht : Tip G L m) (hy : Y ⊆ L) (hm : m ∈ X) (hz : m ∉ Z)
    (h : Apart G L X Y Z) :
    m ∉ Y ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m) := by
  have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
  rw [erase_eq_of_notMem hz]
  refine ⟨fun e => h m hm m e (selfLink G _ _ hz),?_⟩
  intro i hi j hj e
  have hyj := mem_of_mem_erase hj
  rcases mem_union.mp hi with hi|hi
  · exact h _ (mem_of_mem_erase hi) _ hyj (linkExtend (erase_subset _ _) e)
  · apply h m hm j hyj
    simpa only [insert_erase ht.mem] using propagate (notMem_erase m L) hz hs
      (mem_erase.mpr ⟨ne_of_mem_erase hj,hy hyj⟩) hi e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem lower (ht : Tip G L m) (hx : X ⊆ L) (hy : Y ⊆ L) (hs : m ∈ X ∪ Y ∪ Z)
    (h : Apart G L X Y Z) :
    ((m ∉ Y ∨ m ∈ Z) ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) ∨
    ((m ∉ X ∨ m ∈ Z) ∧ Apart G (L.erase m) (Y.erase m ∪ G m) (X.erase m) (Z.erase m)) := by
  by_cases hz : m ∈ Z
  · have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
      ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
    have hxy : Apart G (L.erase m) (X.erase m) (Y.erase m) (Z.erase m) := by
      intro i hi j hj e
      apply h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      simpa only [insert_erase ht.mem,insert_erase hz] using
        retain (notMem_erase m L) (notMem_erase m Z) (erase_subset_erase m hx hi)
          (erase_subset_erase m hy hj) e
    by_cases hp : Apart G (L.erase m) (G m) (Y.erase m) (Z.erase m)
    · exact .inl ⟨.inr hz,fun i hi => (mem_union.mp hi).elim (hxy i) (hp i)⟩
    unfold Apart at hp
    push Not at hp
    obtain ⟨p,pp,j,hj,u⟩ := hp
    refine .inr ⟨.inr hz,?_⟩
    intro q hq i hi w
    rcases mem_union.mp hq with hq|hq
    · exact turnApart hxy _ hq _ hi w
    apply h _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
    simpa only [insert_erase ht.mem,insert_erase hz] using
      collide (notMem_erase m L) (notMem_erase m Z) hs hq pp
        (erase_subset_erase m hx hi) (erase_subset_erase m hy hj) w u
  rcases mem_union.mp ((mem_union.mp hs).resolve_right hz) with e|e
  · obtain ⟨a,b⟩ := eraseLeft ht hy e hz h
    exact .inl ⟨.inl a,b⟩
  · obtain ⟨a,b⟩ := eraseLeft ht hx e hz (turnApart h)
    exact .inr ⟨.inl a,b⟩

theorem color (hg : Acyclic G) (hL : L = ancestors G (X ∪ Y ∪ Z))
    (h : Apart G L X Y Z) : Painting G L X Y Z := by
  induction L using Finset.strongInduction generalizing X Y Z with
  | H L ih =>
    have hu : X ∪ Y ∪ Z ⊆ L := hL.symm ▸ ancSelf G _
    have hx : X ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_left _ hi))
    have hy : Y ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_right _ hi))
    have hz : Z ⊆ L := subset_union_right.trans hu
    obtain ⟨r,hr⟩ := hg
    by_cases he : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image r he
      have ht : Tip G L m := ⟨hm,fun i hi => by rw [hL] at hi ⊢; exact paClosed G _ hi,
        fun i hi hj => (not_lt_of_ge (hmax _ hi)) (hr i m hj)⟩
      obtain ⟨hs,e⟩ := ancShrink hL ht
      rcases lower ht hx hy hs h with ⟨hn,h'⟩|⟨hn,h'⟩
      · refine grow ht hn (ih _ (erase_ssubset hm) ?_ h')
        rw [e]; congr 1; ext; simp; tauto
      · refine mirror (grow ht hn (ih _ (erase_ssubset hm) ?_ h'))
        rw [e]; congr 1; ext; simp; tauto
    · exact ⟨fun _ => True,fun _ _ _ => trivial,fun i hi => (he ⟨i,hy hi⟩).elim,
        fun k hk => (he ⟨k,hk⟩).elim⟩


/-- A single strictly positive model witnesses dependence with the same
strict sign in every stratum of the conditioning variables. -/
theorem uniformWitness (hg : Acyclic G) (h : ¬ DSep G X Y Z) :
    ∃ i ∈ X, ∃ j ∈ Y, Link G (ancestors G (X ∪ Y ∪ Z)) Z i j := by
  by_contra! hn
  have e := color hg (X := X) (Y := Y) (Z := Z) rfl hn
  exact h ⟨paintedSep e,paintedSep (by rw [union_comm Y X]; exact mirror e)⟩

theorem singleton (hg : Acyclic G) (h : ¬ DSep G {i} {j} Z) :
    Link G (ancestors G ({i} ∪ {j} ∪ Z)) Z i j := by
  simpa only [mem_singleton,exists_eq_left] using uniformWitness hg h

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Adjust (G : Graph ι) (B : Finset ι) (t y : ι) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : LawOn G V) (x : ι → V),
    ∑ z ∈ off B x, marg M.joint B z * cond M.joint {y} (B ∪ {t}) z = M.effect t y x

noncomputable def mean (M : LawOn G V) (Z : Finset ι) (g : (ι → V) → ℝ) (x : ι → V) :=
  moment M Z x g / marg M.joint Z x

theorem oneMoment (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    moment M Z x (fun _ => 1) = marg M.joint Z x := by simp [moment]

theorem pos (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    0 < marg M.joint Z x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) Z (prod_pos fun i _ => M.pos i x (x i))

theorem sumScore (P : (ι → V) → ℝ) (S : Finset ι) (hy : y ∉ S)
    (g : V → ℝ) (x : ι → V) :
    ∑ u, marg P (insert y S) (Function.update x y u) * g u =
    marg (fun w => P w*g (w y)) S x := by
  rw [← sum_marg_insert _ hy]
  refine sum_congr rfl fun u _ => ?_
  rw [marg,marg,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  simp only [(mem_filter.mp hw).2 y (mem_insert_self _ _),Function.update_self]

theorem offUpdate (hy : y ∉ B) (x : ι → V) (u : V) (k : (ι → V) → ℝ) :
    ∑ z ∈ off B (Function.update x y u), k z =
    ∑ z ∈ off B x, k (Function.update z y u) := by
  symm
  refine sum_nbij' (fun w => Function.update w y u) (fun w => Function.update w y (x y))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,(mem_filter.mp hw).2 i hi]
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,(mem_filter.mp hw).2 i hi,Function.update_of_ne e]
  · intro w hw
    rw [Function.update_idem,← (mem_filter.mp hw).2 _ hy,Function.update_eq_self]
  · intro w hw
    have h : w y = u := by simpa using (mem_filter.mp hw).2 _ hy
    rw [Function.update_idem,← h,Function.update_eq_self]

theorem adjScore (h : Adjust G B t y) (hy : y ∉ B) (hyt : y ≠ t)
    (M : LawOn G V) (g : V → ℝ) (x : ι → V) :
    ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) (fun w => g (w y)) z =
    ∑ u, M.effect t y (Function.update x y u) * g u := by
  have hn : y ∉ B ∪ {t} := by simp [hy,hyt]
  have e (z : ι → V) (u : V) (S : Finset ι) (a : y ∉ S) :
      marg M.joint S (Function.update z y u) = marg M.joint S z :=
    marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ y by rintro rfl; contradiction) _ _)
  simp only [← h V M,offUpdate hy,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun z hz => ?_
  simp only [cond,e _ _ B hy,e _ _ _ hn,singleton_union,mul_assoc,← mul_sum,div_mul_eq_mul_div,
    ← sum_div,sumScore _ _ hn]
  rfl


end Signed
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem antiAdjust {H : Graph ι} (hs : H.Sub G) (h : Adjust G B t y) : Adjust H B t y :=
  fun _ _ _ M x => h _ (M.lift hs) x

end Signed
section
open Binary Signed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y m : Fin n}
variable {B : Finset (Fin n)}

theorem adjustBlocked (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hs : DSep G {t} {y} B) (p : Reaches G t y) : False := by
  let M := signalModel G t
  let x : Fin n → Fin 2 := fun _ => 0
  let w := Function.update x t (1 : Fin 2)
  have e : M.effect t y x = M.effect t y w := by
    rw [← h _ M,← h _ M,offUpdate ht]
    refine sum_congr rfl fun z hz => ?_
    have hc (u) : cond M.joint {y} (B ∪ {t}) u = cond M.joint {y} B u := by
      rw [union_comm]
      exact markov hg M hs.symm _
    have nt : t ∉ {y} ∪ B := by simp [Ne.symm hy,ht]
    have g (i) (hi : i ∈ {y} ∪ B) : Function.update z t (1 : Fin 2) i = z i :=
      Function.update_of_ne (show i ≠ t by rintro rfl; contradiction) _ _
    rw [hc,hc,marg_congr M.joint B (fun i hi => g i (mem_union_right _ hi)),
      cond_congr M.joint {y} B g]
  have e1 : M.doJoint {t} w = doAt G t 1 := by
    funext z
    unfold M w doAt
    simp [Model.doJoint]
  unfold Model.effect at e
  rw [e1,show M.doJoint {t} x = doAt G t 0 from rfl,
    do_single G t hg 0 y hy,do_single G t hg 1 y hy,firstMoment_zero G hg,
    show w y = 0 by simp [w,hy,x],show bitSign 0 = -1 by simp [bitSign]] at e
  linarith [firstMoment_pos G hg t y p]

theorem noThrough (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hb : y ∉ B) (hm : m ∈ B) (p : Reaches G t m) (q : Reaches G m y) : False := by
  classical
  let W (i) := Reaches G m i ∧ i ≠ m
  let H : Graph (Fin n) := fun i => if W i then (G i).filter (Reaches G m) else G i
  have hs : H.Sub G := fun i => by unfold H; split; exact filter_subset _ _; exact Subset.rfl
  have nn : ¬ Reaches G m t := reaches_asymm_of_ne hg p (fun e => ht (e ▸ hm))
  have first {i j} (a : Reaches G i j) (b : Reaches G j m) : Reaches H i j := by
    induction a with
    | refl => exact .refl
    | @tail i j _ e ih =>
      have n : ¬ W j := fun u => reaches_asymm_of_ne hg u.1 u.2 b
      exact (ih (b.head e)).tail (by simpa [H,n] using e)
  have second {j} (a : Reaches G m j) : Reaches H m j := by
    induction a with
    | refl => exact .refl
    | @tail i j d e ih =>
      exact ih.tail (by by_cases hw : W j <;> simp [H,hw,e,d])
  apply adjustBlocked (acyclic_subgraph hg hs) (antiAdjust hs h) ht hy _
    ((first p .refl).trans (second q))
  have eq (i j) (hj : j ∈ insert i (H i)) (hn : j ∉ B) : W i ↔ W j := by
    rcases mem_insert.mp hj with rfl|e
    · rfl
    have g := hs _ e
    refine ⟨fun hi => ⟨?_,fun a => hn (a.symm ▸ hm)⟩,fun u => ⟨u.1.tail g,?_⟩⟩
    · rw [show H i = (G i).filter (Reaches G m) by simp [H,hi]] at e
      exact (mem_filter.mp e).2
    · rintro rfl; exact mem_parent_no_reverse hg g u.1
  apply DSep.symm
  exact paintSep (L := univ) ⟨W,fun i hi _ => by
      rw [mem_singleton.mp hi]
      exact ⟨q,fun e => hb (e.symm ▸ hm)⟩,
    fun i hi _ u => nn (mem_singleton.mp hi ▸ u.1),
    fun k _ i hi j hj a b => (eq _ _ hi a).symm.trans (eq _ _ hj b)⟩ (subset_univ _)

end
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

noncomputable def gap (M : LawOn G V) (B : Finset ι) (t : ι) (f : (ι → V) → ℝ)
    (x : ι → V) := mean M B f x - mean M (B ∪ {t}) f x

noncomputable def cv (M : LawOn G V) (Z : Finset ι) (f g : (ι → V) → ℝ)
    (x : ι → V) := mean M Z (fun w => f w * g w) x - mean M Z f x * mean M Z g x

noncomputable def test (M : LawOn G V) (B : Finset ι) (t : ι) (g : (ι → V) → ℝ)
    (x : ι → V) := ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) g z

theorem cvPos (M : LawOn G V) {f g : V → ℝ} {x : ι → V}
    (h : 0 < delta M Z p y f g x) :
    0 < cv M Z (fun z => f (z p)) (fun z => g (z y)) x := by
  rw [delta,oneMoment] at h
  unfold cv mean
  dsimp only
  rw [div_mul_div_comm,div_sub_div _ _ (massPos _ _ _) (mul_ne_zero (massPos _ _ _) (massPos _ _ _))]
  apply div_pos _ (mul_pos (pos M _ _) (mul_pos (pos M _ _) (pos M _ _)))
  convert mul_pos h (pos M Z x) using 1
  ring

theorem momentScale (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ) (x) (r : ℝ) :
    moment M Z x (fun w => r * f w) = r * moment M Z x f := by
  simp only [moment,marg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem meanReads (M : LawOn G V) (S : Finset ι) (g : (ι → V) → ℝ) :
    Reads S (mean M S g) := fun x z e => by
  rw [mean,mean,moment,moment,marg_congr _ S e,marg_congr M.joint S e]

theorem meanCongr (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ)
    (x : ι → V) (hn : m ∉ Z) (u : V) :
    mean M Z f (Function.update x m u) = mean M Z f x :=
  meanReads _ _ _ _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)

noncomputable def scaling (s : ℝ) := (2-s)/8

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem scaleBound {f : (ι → V) → ℝ} (hf : ∀ w, |f w| ≤ 2) (s : ℝ)
    (hs : 0 ≤ s) (he : s ≤ 2) (w : ι → V) : |scaling s * f w| < 1 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ scaling s by unfold scaling; linarith)]
  unfold scaling
  nlinarith [hf w,abs_nonneg (f w)]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem scaleRead {f : (ι → V) → ℝ} (hf : Reads (G m) f) (s : ℝ) :
    Reads (G m) (fun w => scaling s * f w) :=
  fun z w e => congrArg _ (hf z w e)

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2)

noncomputable def tune (hm : m ∉ L) (hp : G m ⊆ L)
    (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :=
  modify D hm hp _ (scaleRead hf s) (scaleBound hb s hs he)

include hf hb in
theorem tunedMoment (hz : m ∉ Z) (x : ι → V) (u : V) (g : (ι → V) → ℝ) (hg : Reads L g) :
    moment (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u) g =
      D.mass u * marg D.law.joint Z x *
       (mean D.law Z g x + scaling s * D.read u * mean D.law Z (fun w => f w * g w) x) := by
  have e (k : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) k = moment D.law Z x k :=
    marg_congr _ _ fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  unfold tune
  rw [atSimple _ _ _ _ _ _ hz _ hg,e,e,Function.update_self]
  simp only [mul_assoc (scaling s),momentScale]
  unfold mean
  have a := massPos D.law Z x
  rw [mul_assoc (D.mass u) (marg _ _ _),mul_add (marg _ _ _),mul_div_cancel₀ _ a,
    mul_left_comm (marg _ _ _) (scaling s),mul_left_comm (marg _ _ _) (D.read u),mul_div_cancel₀ _ a]
  ring

theorem tunedMass (hz : m ∉ Z) (x : ι → V) (u : V) :
    marg (tune D hm hp hf hb s hs he).law.joint (insert m Z) (Function.update x m u) =
      D.mass u * marg D.law.joint Z x * (1 + scaling s * D.read u * mean D.law Z f x) := by
  have e := tunedMoment D hm hp hf hb s hs he hz x u _ readsOne
  have a : mean D.law Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]
  simpa only [oneMoment,mul_one,a] using e

include hm hp hf hb hs he in
theorem denomNe (hz : m ∉ Z) (x : ι → V) (u : V) :
    1 + scaling s * D.read u * mean D.law Z f x ≠ 0 := by
  have ne := massPos (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u)
  rw [tunedMass D hm hp hf hb s hs he hz] at ne
  exact right_ne_zero_of_mul ne

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

open Relay Lines
theorem splitScalar (m p r a b c d s : ℝ) (hs : r*r = 1) (_hp : p ≠ 0)
    (hne : 1+s*r*b ≠ 0) :
    m*p*(1+s*r*a)*((c+s*r*d)/(1+s*r*b)) =
    m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))) +
      s^2 * (m*(p*(a-b)*(d-b*c))/(1+s*r*b)) := by
  rw [← mul_div_assoc,← mul_div_assoc]
  symm
  rw [eq_div_iff hne,add_mul,div_mul_cancel₀ _ hne]
  symm
  have w : m*p*(1+s*r*a)*(c+s*r*d) =
      (m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))))*(1+s*r*b) + s^2*(m*(p*(a-b)*(d-b*c))) := by
    linarith only [congrArg (fun u => u*(m*p*s^2*(a-b)*(d-b*c))) hs]
  exact w

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

noncomputable def coefficient (D : Device G L V) (B : Finset ι) (t : ι)
    (f g : (ι → V) → ℝ) (_x : ι → V) (z : ι → V) (u : V) (s : ℝ) :=
  D.mass u * (marg D.law.joint B z * gap D.law B t f z *
    cv D.law (B ∪ {t}) f g z) / (1+scaling s * D.read u * mean D.law (B ∪ {t}) f z)

include hg hn ht in
theorem expansion (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t g x =
    test D.law B t g x + scaling s ^ 2 *
      (∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s) := by
  have nz : m ∉ B ∪ {t} := by simp [hn,ht]
  rw [test,test,sum_off_insert hn,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  let p := marg D.law.joint B z
  let a := mean D.law B f z
  let c := mean D.law (B ∪ {t}) g z
  let b := mean D.law (B ∪ {t}) f z
  let d := mean D.law (B ∪ {t}) (fun w => f w*g w) z
  let r := scaling s
  let l (u : V) := D.mass u*(p*c)+D.mass u*D.read u*(p*r*(a*c+(d-b*c)))
  have sl : (∑ u, l u) = p*c := by
    simp only [l,sum_add_distrib,← sum_mul,D.total,D.balance,one_mul,zero_mul,add_zero]
  change _ = p*c + _
  rw [← sl,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [insert_union,mean,tunedMoment D hm hp hf hb s hs he nz z u g hg,
    tunedMass D hm hp hf hb s hs he nz,tunedMass D hm hp hf hb s hs he hn,
    mul_div_mul_left _ _ (mul_ne_zero (D.positive _).ne' (massPos _ _ _))]
  exact splitScalar _ p _ a b c d r (D.sq u) (massPos _ _ _)
    (denomNe D hm hp hf hb s hs he nz z u)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}
open Lines Relay
def Fixed (G : Graph ι) (L B : Finset ι) (m t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : (ι → V) → ℝ) (hf : Reads (G m) f)
    (hb : ∀ w, |f w| ≤ 2) (g : V → ℝ) (_hg : Good g) (x : ι → V) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    test D.law B t (fun w => g (w y)) x
variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

include hm hp hf hb hn ht hg in
theorem response
    (h : ∀ (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
      test (tune D hm hp hf hb s hs he).law (insert m B) t g x = test D.law B t g x) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z * cv D.law (B ∪ {t}) f g z = 0 := by
  let a (s) := ∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s
  have ps : Poly scaling := by
    rw [show scaling = fun s => 1/4+s*(-1/8) by funext; unfold scaling; ring]
    exact affine _ _
  have pa : Regular a := by
    refine sumRegular _ (fun z s => ∑ u, coefficient D B t f g x z u s) (fun z _ =>
      sumRegular _ _ (fun u _ => ?_))
    refine ratio (const _) ((const 1).add ((ps.mul (const _)).mul (const _))) ?_
    intro s hs
    exact denomNe D hm hp hf hb s (by rcases hs with h|h; exact h.1; linarith)
      (by rcases hs with h|h; linarith [h.2]; linarith) (by simp [hn,ht]) z u
  have e : a 2 = 0 := by
    apply pa.atTwo (const 0)
    intro s hs h1
    have he : s ≤ 2 := by linarith
    have eq := h s hs he
    rw [expansion D hm hp hf hb hg hn ht x s hs he,add_eq_left] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by unfold scaling; linarith))
  simpa only [a,coefficient,show scaling 2 = 0 by unfold scaling; norm_num,zero_mul,
    add_zero,div_one,← sum_mul,D.total,one_mul] using e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem doSum (M : LawOn G V) (ht : m ≠ t)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (w x : ι → V) :
    ∑ u, M.doJoint {t} x (Function.update w m u) =
    if w t = x t then ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) else 0 := by
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne (Ne.symm ht)]
  split
  · rename_i hw
    have e (u : V) : ∏ i ∈ univ \ {t}, M.cpt i (Function.update w m u) (Function.update w m u i) =
        M.cpt m w u * ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) := by
      rw [← mul_prod_erase _ _ (show m ∈ univ \ {t} by simp [ht]),h,Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by rw [h,Function.update_of_ne (ne_of_mem_erase hi)])
    simp only [e,← sum_mul,M.norm m w,one_mul]
  · simp

theorem tipEff (M N : LawOn G V) (ht : m ≠ t) (hy : y ≠ m)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (k : ∀ i w u, N.cpt i (Function.update w m u) = N.cpt i w)
    (e : ∀ i, i ≠ m → M.cpt i = N.cpt i) (x : ι → V) :
    M.effect t y x = N.effect t y x := by
  have eq (R : LawOn G V) : R.effect t y x =
      ∑ w ∈ off (({y} : Finset ι)ᶜ.erase m) x, ∑ u, R.doJoint {t} x (Function.update w m u) := by
    rw [← sum_off_insert (notMem_erase _ _),insert_erase (by simp [Ne.symm hy])]
    simp [Model.effect,marg,off]
  rw [eq M,eq N]
  refine sum_congr rfl fun w _ => ?_
  rw [doSum M ht h,doSum N ht k]
  split
  · exact prod_congr rfl fun i hi => by rw [e i (ne_of_mem_erase hi)]
  · rfl

theorem sameTip (h : Adjust G (insert m B) t y) (hy : y ∉ insert m B)
    (hyt : y ≠ t) (hn : m ∉ B) (ht : m ≠ t) (hyl : y ∈ L) : Fixed G L B m t y := by
  intro V _ _ D hm hp f hf hb g _ x s hs he
  let R (r) (hr : 0 ≤ r) (hu : r ≤ 2) := tune D hm hp hf hb r hr hu
  have e (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 2) := adjScore h hy hyt (R r hr hu).law g x
  have e0 := e 2 (by norm_num) le_rfl
  have eq : ∀ w, (R s hs he).law.effect t y w =
      (R 2 (by norm_num) le_rfl).law.effect t y w := by
    have a (r hr hu i w u) : (R r hr hu).law.cpt i (Function.update w m u) = (R r hr hu).law.cpt i w := by
      have eg (j) (hj : j ∈ L) : Function.update w m u j = w j :=
        Function.update_of_ne (show j ≠ m by rintro rfl; contradiction) _ _
      funext v
      simp only [R,tune,modify,D.only i _ _ eg,hf.mono hp _ _ eg]
    intro w
    exact tipEff _ _ ht (fun e => hy (mem_insert.mpr (.inl e))) (a _ _ _) (a _ _ _)
      (fun i hi => by simp [R,tune,modify,hi]) w
  have e1 := e s hs he
  simp only [eq] at e1
  have ez := expansion D hm hp hf hb (readLocal hyl g) hn ht x 2 (by norm_num) le_rfl
  rw [show scaling 2 = 0 by unfold scaling; norm_num,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at ez
  exact (e1.trans e0.symm).trans ez

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem dualMoment (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (dual D E).law Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment D.law Z (fun i => (x i).1) f * moment E.law Z (fun i => (x i).2) g :=
  tensorM _ _ _ _ _

theorem dualMass (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W) :
    marg (dual D E).law.joint Z x = marg D.law.joint Z (fun i => (x i).1) *
      marg E.law.joint Z (fun i => (x i).2) := by
  simpa only [mul_one,oneMoment] using dualMoment D E Z x (fun _ => 1) (fun _ => 1)

theorem dualMean (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    mean (dual D E).law Z (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) x =
      mean D.law Z f (fun i => (x i).1) * mean E.law Z g (fun i => (x i).2) := by
  rw [mean,mean,mean,dualMoment,dualMass,div_mul_div_comm]

theorem meanOne (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    mean M Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]

theorem dualGap (D : Device G L V) (E : Device G L W) (B : Finset ι) (t : ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) :
    gap (dual D E).law B t (fun w => f (fun i => (w i).1)) x =
      gap D.law B t f (fun i => (x i).1) := by
  have e (Z) := dualMean D E Z x f (fun _ => 1)
  simp only [mul_one,meanOne] at e
  rw [gap,e,e]; rfl

theorem cvLeft (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).1)) (fun w => g (fun i => (w i).2)) x = 0 := by
  have a := dualMean D E Z x f (fun _ => 1)
  have b := dualMean D E Z x (fun _ => 1) g
  simp only [mul_one,one_mul,meanOne] at a b
  rw [cv,dualMean D E Z x f g,a,b,sub_self]

theorem cvRight (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).2)) (fun w => g (fun i => (w i).2)) x =
    cv E.law Z f g (fun i => (x i).2) := by
  have e (k : (ι → W) → ℝ) := dualMean D E Z x (fun _ => 1) k
  simp only [one_mul,meanOne] at e
  rw [cv,cv,e (fun w => f w*g w),e f,e g]

theorem meanAdd (M : LawOn G V) (Z : Finset ι) (x : ι → V) (f g : (ι → V) → ℝ) :
    mean M Z (fun w => f w + g w) x = mean M Z f x + mean M Z g x := by
  simp only [mean,moment,marg,mul_add,sum_add_distrib,add_div]

theorem pullSum (B : Finset ι) (x : ι → V) (y : ι → W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    ∑ z ∈ off B (join (x,y)), f (fun i => (z i).1)*g (fun i => (z i).2) =
      (∑ z ∈ off B x, f z) * ∑ w ∈ off B y, g w := by
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product' (f := fun z w => f z * g w)]
  symm
  refine sum_nbij' (unzip ι V W) (unzip ι V W).symm ?_ ?_ (fun _ _ => Equiv.symm_apply_apply _ _)
    (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => Prod.ext ((mem_filter.mp a).2 i hi)
       ((mem_filter.mp b).2 i hi)⟩
  · intro z hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.fst ((mem_filter.mp hz).2 i hi)⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.snd ((mem_filter.mp hz).2 i hi)⟩⟩

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Null (G : Graph ι) (L B : Finset ι) (t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (f : V → ℝ), Good f → ∀ x : ι → V,
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t (fun w => f (w y)) z = 0

theorem polar (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (g : V → ℝ) (hg : Good g) (x : ι → V)
    (f k : (ι → V) → ℝ) (hf : Reads (G m) f) (hk : Reads (G m) k)
    (bf : ∀ z, |f z| ≤ 1) (bk : ∀ z, |k z| ≤ 1)
    (e : ∀ z, cv D.law (B ∪ {t}) f (fun w => g (w y)) z = 0) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z *
      cv D.law (B ∪ {t}) k (fun w => g (w y)) z = 0 := by
  let a (w) := f w + k w
  have ha : Reads (G m) a := fun z w u => by simp [a,hf z w u,hk z w u]
  have ba (w) : |a w| ≤ 2 := by unfold a; exact (abs_add_le _ _).trans (by linarith [bf w,bk w])
  have c (u) (r : Reads (G m) u) (b : ∀ z, |u z| ≤ 2) :=
    response D hm hp r b (readLocal hy g) hn ht x (h V D hm hp _ r b g hg x)
  have u := c a ha ba
  have v := c k hk (fun z => by linarith [bk z])
  rw [← u]; conv_rhs => rw [show _ = _ - (0 : ℝ) from (sub_zero (∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t a z * cv D.law (B ∪ {t}) a (fun w => g (w y)) z)).symm,← v,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have he := e z
  unfold cv at he
  simp only [a,gap,cv,add_mul,meanAdd]
  rw [sub_eq_zero.mp he]
  ring

theorem fixedNull (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) (hp' : p ∈ G m) (hq : q ∈ G m)
    (w : Link G L (B ∪ {t}) q y) : Null G L B t p := by
  intro V _ _ D f hf x
  obtain ⟨W,F,E,⟨u⟩,K,k,g,hk,hg,r⟩ := w
  let l (z : ι → V) := f (z p)
  let a (z : ι → W) := k (z q)
  let b (z : ι → W) := g (z y)
  let P (z : ι → V) := marg D.law.joint B z * gap D.law B t l z
  let Q (z : ι → W) := marg K.law.joint B z * cv K.law (B ∪ {t}) a b z
  let x' : ι → W := fun _ => u
  have ne : 0 < ∑ z ∈ off B x', Q z :=
    sum_pos (fun z _ => mul_pos (pos _ _ _) (cvPos K.law (r z)))
      ⟨x',mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have e := polar h hm hp hn ht hy (dual D K) (fun u => g u.2) (fun x => hg _) (join (x,x'))
    (fun w => l (fun i => (w i).1)) (fun w => a (fun i => (w i).2))
    (fun z w e => by simp [l,e _ hp']) (fun z w e => by simp [a,e _ hq])
    (fun z => hf _) (fun z => hk _) (fun z => cvLeft D K _ z l b)
  apply (mul_eq_zero.mp (show (∑ z ∈ off B x, P z) * (∑ z ∈ off B x', Q z) = 0 from ?_)).resolve_right ne.ne'
  rw [← pullSum,← e]
  refine sum_congr rfl fun z _ => ?_
  rw [dualMass,dualGap D K B t z l,cvRight D K _ z a b]
  unfold P Q
  ring

theorem nullTest (h : Null G L B t y) (D : Device G L V) (f : V → ℝ) (hf : Good f)
    (x : ι → V) :
    test D.law B t (fun w => f (w y)) x = moment D.law ∅ x (fun w => f (w y)) := by
  have e := h V D f hf x
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero] at e
  rw [test,← e]
  have u := sumMargSet (fun w => D.law.joint w * f (w y)) (A := ∅) (B := B) (by simp) x
  rw [union_empty] at u
  rw [moment,← u]
  refine sum_congr rfl fun z _ => ?_
  exact mul_div_cancel₀ _ (massPos D.law B z)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem Null.untune (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (_hn : m ∉ B) (_ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (f) (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (g) (hg : Good g) (x : ι → V) (s hs he) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    moment D.law ∅ x (fun w => g (w y)) := by
  rw [nullTest h _ g hg]
  exact (freeSimple D hm hp _ (scaleRead hf s) (scaleBound hb s hs he) (notMem_empty _)
    _ (readLocal hy g) x).1

theorem Null.shrink (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) :
    Null G L B t y ∧ Fixed G L B m t y := by
  have id (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V) (g) (hg : Good g) (x : ι → V) :
      test D.law B t (fun w => g (w y)) x = moment D.law ∅ x (fun w => g (w y)) := by
    have er : Reads (G m) (fun _ : ι → V => 0) := fun _ _ _ => rfl
    have eb (w : ι → V) : |(0 : ℝ)| ≤ 2 := by norm_num
    have u := h.untune hm hp hn ht hy D _ er eb g hg x 2 (by norm_num) le_rfl
    rw [expansion D hm hp er eb (readLocal hy g) hn ht x,show scaling 2 = 0 by unfold scaling; norm_num,
      zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at u
    exact u
  constructor
  · intro V _ _ D g hg x
    simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
    rw [← test,id V D g hg]
    have u := sumMargSet (fun w => D.law.joint w * g (w y)) (A := ∅) (B := B) (by simp) x
    rw [union_empty] at u
    rw [moment,← u]
    exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos D.law B z)
  · intro V _ _ D hm hp f hf hb g hg x s hs he
    rw [id V D g hg]
    exact h.untune hm hp hn ht hy D f hf hb g hg x s hs he

theorem noLinkEmpty (h : Null G L ∅ t y) : ¬ Link G L ∅ t y := by
  rintro ⟨V,F,E,⟨a⟩,D,f,g,hf,hg,u⟩
  let x : ι → V := fun _ => a
  let k (w : ι → V) := g (w y)
  let M := D.law
  let P (w) := M.joint w * k w
  have h1 (b : V) := nullTest h D g hg (Function.update x t b)
  have e (b : V) : marg P {t} (Function.update x t b) * marg M.joint ∅ x =
      moment M ∅ x k * marg M.joint {t} (Function.update x t b) := by
    have c := h1 b
    rw [test,off_empty,sum_singleton,empty_union,mean,← mul_div_assoc,div_eq_iff (massPos _ _ _)] at c
    unfold moment at c
    simp only [marg_empty] at c
    rw [mul_comm,marg_empty,show moment M ∅ x k = _ from marg_empty _ _]
    exact c
  have o := sumScore M.joint ∅ (notMem_empty t) f x
  have w := sumScore P ∅ (notMem_empty t) f x
  have h0 : moment M ∅ x (fun z => f (z t)*g (z y)) =
      marg (fun z => P z * f (z t)) ∅ x := by
    refine sum_congr rfl fun z _ => ?_
    dsimp [P,k]; ring
  have z := u x
  change 0 < delta M ∅ t y f g x at z
  rw [delta,oneMoment,h0,← w,moment,← o,sum_mul,sum_mul,sub_pos] at z
  apply z.not_ge
  apply le_of_eq
  refine sum_congr rfl fun b _ => ?_
  rw [mul_right_comm,LawfulSingleton.insert_empty_eq, e b]
  change _ = _ * moment M ∅ x k
  ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem collect (hg : Acyclic G) (hs : ∀ i ∈ X, DSep G {i} {y} Z) : DSep G X {y} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hj
  have h := markov hg M (hs i hi) (nil _)
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
    singleton_union,singleton_union] at h
  exact sub_eq_zero.mpr h

theorem shut (hg : Acyclic G) (h : DSep G {t} {y} B)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ≠ m)
    (hs : ∀ i ∈ ancestors G ({t} ∪ {y} ∪ insert m B), m ∉ G i)
    (hc : ∀ p ∈ G m, DSep G {p} {y} B) : DSep G {t} {y} (insert m B) := by
  let U := ancestors G ({t} ∪ {y} ∪ insert m B)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,hs⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  have q : DSep G ({t} ∪ G m) {y} B := collect hg fun i hi => by
    rcases mem_union.mp hi with hi|hi
    · rwa [mem_singleton.mp hi]
    · exact hc i hi
  have u : Painting G U {t} {y} (insert m B) := by
    apply grow tip (.inr (mem_insert_self _ _))
    rw [e,erase_eq_of_notMem (show m ∉ ({t} : Finset ι) by simp [ht]),
        erase_eq_of_notMem (show m ∉ ({y} : Finset ι) by simp [Ne.symm hy]),erase_insert hn]
    rw [show ({t} ∪ {y} ∪ insert m B).erase m ∪ G m =
        ({t} ∪ G m) ∪ {y} ∪ B by
          ext i
          by_cases he : i = m
          · simp [he,ht,Ne.symm hy,hn]
          · simp [he]; tauto]
    exact ofSep q
  exact paintSep u Subset.rfl

theorem inside (hc : ∀ i ∈ L, G i ⊆ L) (hu : X ⊆ L) : ancestors G X ⊆ L := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  suffices ∀ {k}, Reaches G i k → k ∈ L → i ∈ L from this p (hu hj)
  intro k e
  induction e with
  | refl => exact id
  | tail _ q ih => exact fun hk => ih (hc _ hk q)

theorem useFixed (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : Fixed G L B m t y) :
    (∀ p ∈ G m, Null G L B t p) ∨ (∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})) := by
  by_cases h : ∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})
  · exact .inr h
  push Not at h
  obtain ⟨q,hq,w⟩ := h
  have u := linkExtend (inside hc (union_subset
    (union_subset (singleton_subset_iff.mpr (hp hq)) (singleton_subset_iff.mpr hyl))
    (union_subset hbl (singleton_subset_iff.mpr htl)))) (singleton hg w)
  exact .inl fun p h' => fixedNull f hm hp (fun e => hm (hbl e))
    (fun e => hm (e.symm ▸ htl)) hyl h' hq u

theorem nullSepSink (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ho : ∀ m ∈ B, ∀ i ∈ L, m ∉ G i)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  induction B using Finset.induction_on generalizing y L with
  | empty =>
    by_contra e
    exact noLinkEmpty h (linkExtend (inside hc (by simp [insert_subset_iff,htl,hyl])) (singleton hg e))
  | @insert m B hm ih =>
    by_cases hy : y ∈ insert m B
    · exact paintSep (L := univ)
        ⟨fun _ => True,fun _ _ _ => trivial,fun i hi he =>
          (he ((mem_singleton.mp hi).symm ▸ hy)).elim,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩ (subset_univ _)
    have mt : m ≠ t := fun e => ht (mem_insert.mpr (.inl e.symm))
    have my : m ≠ y := fun e => hy (mem_insert.mpr (.inl e.symm))
    have ml := hbl (mem_insert_self _ _)
    have htl' := mem_erase.mpr ⟨Ne.symm mt,htl⟩
    have hyl' := mem_erase.mpr ⟨Ne.symm my,hyl⟩
    have hbl' : B ⊆ L.erase m := fun i hi =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,hbl (mem_insert_of_mem hi)⟩
    have ho' := ho m (mem_insert_self _ _)
    have incl (i) (hi : i ∈ L) : G i ⊆ L.erase m := fun j hj =>
      mem_erase.mpr ⟨by rintro rfl; exact ho' i hi hj,hc i hi hj⟩
    have hc' (i) (hi : i ∈ L.erase m) := incl _ (mem_of_mem_erase hi)
    have sn : ∀ p ∈ B, ∀ i ∈ L.erase m, p ∉ G i :=
      fun p h i hi => ho p (mem_insert_of_mem h) _ (mem_of_mem_erase hi)
    have nt : t ∉ B := fun e => ht (mem_insert_of_mem e)
    have h' : Null G (insert m (L.erase m)) (insert m B) t y := by rwa [insert_erase ml]
    obtain ⟨nh,nf⟩ := h'.shrink (notMem_erase m L) (incl _ ml) hm mt hyl'
    have old := ih hc' hyl' htl' hbl' sn nt nh
    rcases useFixed hg hc' hyl' htl' hbl' (notMem_erase m L) (incl _ ml) nf with e|e
    · have new := shut hg old.symm hm my (Ne.symm mt) (fun i hi => ho' i
        (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
        (fun p hp => (ih hc' (incl m ml hp) htl' hbl' sn nt (e p hp)).symm)
      exact new.symm
    apply shut hg old hm mt (Ne.symm my)
      (fun i hi => ho' _ (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
    intro p hp
    by_cases pt : p = t
    · rwa [pt]
    have ne : y ≠ t := by
      rintro rfl
      exact (noSelf (i := y) nt (fair G) (by
        have q := markov hg (fair G) old (nil _)
        rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
          singleton_union] at q
        exact sub_eq_zero.mpr q)).elim
    apply DSep.symm
    apply sepContract hg ne (by simp [Ne.symm pt]) nt _ (.inl old.symm)
    rw [← singleton_union,union_comm]
    exact (e _ hp).symm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem uncutSet {U : Finset ι} (h : U ⊆ Z) (e : DSep (under G U) X Y Z) :
    DSep G X Y Z := by
  induction U using Finset.induction_on generalizing G with
  | empty => rwa [under_empty] at e
  | @insert i U hi ih =>
    have eq : under G (insert i U) = under (under G {i}) U := by
      funext k; ext j; simp [under]; tauto
    rw [eq] at e
    exact uncutCond (h (mem_insert_self _ _)) (ih ((subset_insert i U).trans h) e)

theorem nullSep (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  have hs : (under G B).Sub G := fun _ _ e => (mem_sdiff.mp e).1
  apply uncutSet (Subset.rfl : B ⊆ B)
  refine nullSepSink (by obtain ⟨r,hr⟩ := hg; exact ⟨r,fun i j hj => hr i j (hs i hj)⟩) (fun i hi j hj => hc i hi (hs i hj))
    hyl htl hbl (fun i hi j _ e => (mem_sdiff.mp e).2 hi) ht ?_
  intro V _ _ D f hf x
  let K : Device G L V :=
    ⟨D.law.lift hs,D.mass,D.read,D.sq,D.positive,D.total,D.balance,D.blank,D.only⟩
  exact h V K f hf x

theorem leaves (hg : Acyclic G) (hn : m ∉ Z) (hy : y ≠ m)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ Z), m ∉ G i)
    (h : ∀ q ∈ G m, DSep G {q} {y} Z) : DSep G {m} {y} Z := by
  let U := ancestors G ({m} ∪ {y} ∪ Z)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,ho⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  apply paintSep (L := U) _ Subset.rfl
  apply grow tip (.inl (by simp [Ne.symm hy]))
  rw [erase_singleton,empty_union,erase_eq_of_notMem (show m ∉ ({y} : Finset ι)
    by simp [Ne.symm hy]),erase_eq_of_notMem hn,e]
  rw [show ({m} ∪ {y} ∪ Z).erase m ∪ G m = G m ∪ {y} ∪ Z by
    ext i; by_cases hi : i = m
    · simp [hi,Ne.symm hy,hn]
    · simp [hi]; tauto]
  exact ofSep (collect hg h)

/-- In an adjustment formula a terminal covariate must be removable on
at least one side. -/
theorem adjustLeaf (hg : Acyclic G) (h : Adjust G (insert m B) t y)
    (hy : y ∉ insert m B) (hyt : y ≠ t)
    (hn : m ∉ B) (ht : m ≠ t) (hnt : t ∉ B)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ (B ∪ {t})), m ∉ G i) :
    DSep G {t} {m} B ∨ DSep G {m} {y} (B ∪ {t}) := by
  let U := ancestors G ({m} ∪ {y} ∪ (B ∪ {t}))
  have u : {m} ∪ {y} ∪ (B ∪ {t}) ⊆ U := ancSelf G _
  have inc (i) (hi : i ∈ U) : G i ⊆ U.erase m := fun j hj =>
    mem_erase.mpr ⟨by rintro rfl; exact ho i hi hj,paClosed G _ hi hj⟩
  have hp := inc m (u (by simp))
  have hc (i) (hi : i ∈ U.erase m) : G i ⊆ U.erase m := inc _ (mem_of_mem_erase hi)
  have yl : y ∈ U.erase m :=
    mem_erase.mpr ⟨fun e => hy (mem_insert.mpr (.inl e)),u (by simp)⟩
  have tl : t ∈ U.erase m := mem_erase.mpr ⟨Ne.symm ht,u (by simp)⟩
  have bl : B ⊆ U.erase m := fun i hi =>
    mem_erase.mpr ⟨by rintro rfl; contradiction,u (by simp [hi])⟩
  have nf := sameTip h hy hyt hn ht yl
  rcases useFixed hg hc yl tl bl (notMem_erase _ _) hp nf with e|e
  · left
    apply DSep.symm
    refine leaves hg hn (Ne.symm ht) (fun i hi => ho i ?_) (fun p hp' =>
      (nullSep hg hc (hp hp') tl bl hnt (e p hp')).symm)
    apply ancMon _ hi
    exact union_subset (union_subset (singleton_subset_iff.mpr (u (by simp)))
      (singleton_subset_iff.mpr (mem_of_mem_erase tl))) (bl.trans (erase_subset _ _))
  · exact .inr (leaves hg (by simp [hn,ht]) (ne_of_mem_erase yl) ho e)

end Signed

end Adjustment
namespace Relay

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

def changeSpace (e : ∀ i, V i ≃ U i) : (∀ i, V i) ≃ (∀ i, U i) where
  toFun x i := e i (x i)
  invFun z i := (e i).symm (z i)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

def convertModel (M : Model G V) (e : ∀ i, V i ≃ U i) : Model G U where
  cpt i z u := M.cpt i ((changeSpace e).symm z) ((e i).symm u)
  local_ i z w h := by
    funext a
    rw [M.local_ i ((changeSpace e).symm z) ((changeSpace e).symm w)
      (fun j hj => congrArg (e j).symm (h j hj))]
  pos i z u := M.pos _ _ _
  norm i z := ((e i).symm.sum_comp (M.cpt i ((changeSpace e).symm z))).trans (M.norm _ _)

theorem changeValid (e : ∀ i, V i ≃ U i) (hv : SetFormula.Valid G U (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y) :
    SetFormula.Valid G V (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y := by
  intro M x
  let N := convertModel M e
  let E := changeSpace e
  have eq (z w : ∀ i, V i) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : ∀ i, V i) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have mg (P : (∀ i, V i) → ℝ) (Q : (∀ i, U i) → ℝ) (h : ∀ z, Q (E z) = P z)
      (S : Finset ι) (w) : marg P S w = marg Q S (E w) := by
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]
  have pc (S W : Finset ι) (w) : cond M.joint S W w = cond N.joint S W (E w) := by
    have hm := mg M.joint N.joint (fun z => prod_congr rfl fun i _ => ct z i)
    rw [cond,cond,hm,hm]
  have ef : M.effect t y x = N.effect t y (E x) := by
    apply mg
    intro z
    simp only [Model.doJoint,eq,ct]
  rw [ef,← hv N]
  simp only [SetFormula.eval, sum_filter]
  rw [← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,pc]

end Relay

open Adjustment Adjustment.Signed

-- Interpolate the treatment table to a point mass at a second treatment
-- value. On the original treatment slice both outer conditionals stay
-- fixed. In the inner sum only the second value survives at the endpoint.

section
open Lines Adjustment.Relay
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t y : ι}

noncomputable def score (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) :=
  ∑ z ∈ off (A ∪ B) x, cond P A {t} z * (cond P {y} (B ∪ {t}) z *
    ∑ v, cond P B {t} (Function.update z t v) * cond P {t} A (Function.update z t v))

theorem eval_score {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (hr : Binding R t y) (P : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, hr.treatment, hr.outcome,
    score, union_comm {t} (R 3)]
  refine sum_congr rfl fun z _ => ?_
  congr 2
  exact (sum_off_insert (notMem_empty t) z
    (fun w => cond P (R 3) {t} w * cond P {t} (R 2) w)).trans
      (by rw [off_empty,sum_singleton])

theorem flatten (M : Model G V) (ta : t ∉ A) (ya : y ∉ A) (ab : Disjoint A B)
    (x : ∀ i, V i) (k : (∀ i, V i) → ℝ)
    (hk : ∀ z w, (∀ i ∈ B, w i = z i) → k w = k z) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * k z)) =
    ∑ z ∈ off B x, k z * cond M.joint {y} (B ∪ {t}) z := by
  rw [union_comm A,splitSum ab.symm]
  refine sum_congr rfl fun z _ => ?_
  have ha : Disjoint A ({y} ∪ (B ∪ {t})) := by simp [ya,ab,ta]
  rw [← one_mul (k z * _), ← weights_one M (disjoint_singleton_right.mpr ta) z, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint {y} _ (fixed_off ha hw),hk z w (fixed_off ab hw),mul_comm (k z)]

theorem nonzeroDo (M : Model G V) {W : Finset ι} (x z : ∀ i, V i)
    (h : t ∈ W → z t = x t) : marg (M.doJoint {t} x) W z ≠ 0 := by
  let w := Function.update z t (x t)
  have e (i) (hi : i ∈ W) : z i = w i := by
    by_cases he : i = t
    · subst i; simp [w,h hi]
    · simp [w,he]
  rw [marg_congr _ _ e]
  exact (marg_pos (M.doJoint_nonneg _ _) _ (M.doJoint_pos _ (by simp [w]))).ne'

theorem rare (hg : Acyclic G) (M : Model G V) (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A)
    (ab : Disjoint A B) (x w : ∀ i, V i) (ne : x t ≠ w t)
    (hv : ∀ N : Model G V, score N.joint t y A B x = N.effect t y x) :
    (∑ z ∈ off B x, marg (M.doJoint {t} w) B z *
      cond M.joint {y} (B ∪ {t}) z) = M.effect t y x := by
  let K := tilted M t w
  let P (s : ℝ) (u : ∀ i, V i) := blend s (M.joint u) (K.joint u)
  have law (s hs he) : (mixedTable M K t s hs he).joint = P s :=
    mixedLaw M K t s hs he (fun i hi => by simp [K,tilted,hi])
  have endp : P 2 = M.doJoint {t} w := by
    funext u; unfold P blend K; rw [tiltedLaw]; ring
  have polyM (Z) (z : ∀ i, V i) : Poly (fun s => marg (P s) Z z) := by
    simp only [P,margBlend]
    exact linear _ _
  have regC (U W) (z : ∀ i, V i) (h : t ∈ W → z t = w t) :
      Regular (fun s => cond (P s) U W z) := by
    refine ratio (polyM _ _) (polyM _ _) ?_
    rintro s (⟨hs,he⟩|rfl)
    · rw [← law _ hs he]; exact massPos _ _ _
    rw [endp]; exact nonzeroDo M _ _ h
  have keep (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) (U W) (z : ∀ i, V i)
      (ht : t ∈ W) (hz : z t ≠ w t) : cond (P s) U W z = cond M.joint U W z := by
    have e (S) (h : t ∈ S) : marg (P s) S z = (1-s/2) * marg M.joint S z := by
      have ez : marg (M.doJoint {t} w) S z = 0 := by
        refine sum_eq_zero fun u hu => ?_
        have nu : u t ≠ w t := by rwa [(mem_filter.mp hu).2 _ h]
        simp [Model.doJoint,nu]
      unfold P K
      rw [margBlend,tiltedMarg,ez,blend]; ring
    rw [cond,cond,e _ (mem_union_right _ ht),e _ ht,mul_div_mul_left _ _ (by linarith : 1-s/2 ≠ 0)]
  let b (z : ∀ i, V i) (s : ℝ) :=
    if z t = w t then cond (P s) B {t} z else cond M.joint B {t} z
  let a (z : ∀ i, V i) (s : ℝ) :=
    ∑ v, b (Function.update z t v) s * cond (P s) {t} A (Function.update z t v)
  let f (s : ℝ) := ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * a z s)
  have reg : Regular f := by
    apply sumRegular _ (fun z s => cond M.joint A {t} z *
      (cond M.joint {y} (B ∪ {t}) z * a z s))
    intro z _
    refine (polynomial (const _)).mul ((polynomial (const _)).mul ?_)
    apply sumRegular _ (fun v s => b (Function.update z t v) s *
      cond (P s) {t} A (Function.update z t v))
    intro v _
    refine Regular.mul ?_ (regC _ _ _ (fun h => (ta h).elim))
    unfold b
    split
    · exact regC _ _ _ (fun _ => by assumption)
    exact polynomial (const _)
  have iden : f 2 = M.effect t y x := by
    refine reg.atTwo (const _) ?_
    intro s hs he
    have h := hv (mixedTable M K t s hs he)
    rw [Model.effect,mixedDo,law] at h
    refine Eq.trans ?_ h
    unfold f score
    refine sum_congr rfl fun z hz => ?_
    have nz : z t ≠ w t := by rwa [(mem_filter.mp hz).2 _ (by simp [ta,tb])]
    rw [keep s hs he _ _ _ (mem_singleton_self t) nz,
      keep s hs he _ (B ∪ {t}) _ (by simp) nz]
    congr 2
    refine sum_congr rfl fun v _ => ?_
    unfold b; split
    · rfl
    · rw [keep s hs he B {t} _ (by simp) (by assumption)]
  have fin (z : ∀ i, V i) : a z 2 = marg (M.doJoint {t} w) B z := by
    let u := Function.update z t (w t)
    have val (S : Finset ι) (h : t ∉ S) :
        marg (M.doJoint {t} w) (insert t S) u = marg (M.doJoint {t} w) S z := by
      rw [← sum_marg_insert _ h, sum_eq_single (w t)]
      · intro v _ e
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by simpa using
          (show q t ≠ w t by rw [(mem_filter.mp hq).2 _ (mem_insert_self _ _),Function.update_self]; exact e)
        simp [Model.doJoint,nq]
      · simp
    have ha : marg (M.doJoint {t} w) A u = marg (M.doJoint {t} w) A z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
    have h0 := val ∅ (notMem_empty _)
    rw [insert_empty_eq,marg_empty,M.sum_doJoint hg] at h0
    unfold a
    rw [sum_eq_single (w t)]
    · change b u 2 * cond (P 2) {t} A u = _
      rw [show b u 2 = cond (P 2) B {t} u by simp [b,u],endp,cond,cond,
        union_comm B,singleton_union,singleton_union,val B tb,val A ta,ha,h0,
        div_one,div_self (nonzeroDo M w z (fun h => (ta h).elim)),mul_one]
    · intro v _ e
      have ez : marg (M.doJoint {t} w) ({t} ∪ A) (Function.update z t v) = 0 := by
        refine sum_eq_zero fun q hq => ?_
        have nq : q t ≠ w t := by
          rw [(mem_filter.mp hq).2 _ (by simp),Function.update_self]; exact e
        simp [Model.doJoint,nq]
      rw [endp,cond,ez,zero_div,mul_zero]
    · simp
  unfold f at iden
  simp only [fin] at iden
  rw [flatten M ta ya ab x _ (fun _ _ h => marg_congr _ _ h)] at iden
  exact iden

end

-- Obtain ordinary adjustment when T is a root or B is unaffected by T.
-- In particular this applies to each of the two cuts at T.

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {A B : Finset (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem noInfluence (hg : Acyclic G) (M : Model G V) (h : t ∉ ancestors G B)
    (w z : ∀ i, V i) : marg (M.doJoint {t} w) B z = marg M.joint B z := by
  have cl (i) (hi : i ∈ ancestors G B) := paClosed G B hi
  have eq : marg (tilted M t w).joint B z = marg M.joint B z := by
    rw [marginalAnc hg _ cl (ancSelf G B),marginalAnc hg M cl (ancSelf G B)]
    exact sum_congr rfl fun u _ => prod_congr rfl fun i hi =>
      ite_eq_right (ne_of_mem_of_not_mem hi h)
  rw [tiltedMarg] at eq
  linarith only [eq]

theorem mixRoot (hg : Acyclic G) (M : Model G V) (ht : t ∉ B) (yb : y ∉ B)
    (root : ∀ z w, M.cpt t z = M.cpt t w) (x : ∀ i, V i)
    (h : ∀ w : ∀ i, V i, x t ≠ w t →
      (∑ z ∈ off B x, marg (M.doJoint {t} w) B z * cond M.joint {y} (B ∪ {t}) z) =
      M.effect t y x) :
    (∑ z ∈ off B x, marg M.joint B z * cond M.joint {y} (B ∪ {t}) z) = M.effect t y x := by
  have fac (S : Finset (Fin n)) (w : ∀ i, V i) :
      marg M.joint (S ∪ {t}) w = M.cpt t x (w t) * marg (M.doJoint {t} w) S w := by
    rw [marg,marg,mul_sum,sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    by_cases e : z t = w t
    · have eq : (∀ i ∈ S ∪ {t}, z i = w i) ↔ (∀ i ∈ S, z i = w i) := by simp [e]
      simp only [eq,Model.doJoint,mem_singleton,forall_eq,e,ite_true,← erase_eq]
      split
      · rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),e,root z x]
      · rfl
    · have ne : ¬ ∀ i ∈ S ∪ {t}, z i = w i := fun g => e (g _ (by simp))
      simp [Model.doJoint,e]
  have same (S : Finset (Fin n)) (w : ∀ i, V i) :
      cond M.joint S {t} w = marg (M.doJoint {t} w) S w := by
    have e := fac ∅ w
    rw [empty_union,marg_empty,M.sum_doJoint hg,mul_one] at e
    rw [cond,fac,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  have full (w : ∀ i, V i) :
      (∑ z ∈ off B x, marg (M.doJoint {t} w) B z * cond M.joint {y} (B ∪ {t}) z) =
      M.effect t y x := by
    by_cases e : x t = w t
    · refine Eq.trans ?_ ((total M (disjoint_singleton_right.mpr yb)
        (disjoint_singleton_right.mpr ht) x).trans (same {y} x))
      refine sum_congr rfl fun z hz => ?_
      rw [same B z, M.doJoint_congr {t} (x0 := z) (x0' := w)
        (by simp [(fixed_off (disjoint_singleton_right.mpr ht) hz) t (mem_singleton_self _),e])]
    exact h w e
  have mix (z : ∀ i, V i) :
      marg M.joint B z = ∑ v, M.cpt t x v * marg (M.doJoint {t} (Function.update x t v)) B z := by
    rw [← sum_marg_insert _ ht z]
    refine sum_congr rfl fun v _ => ?_
    rw [← singleton_union,union_comm,fac,Function.update_self,
        M.doJoint_congr {t} (x0 := Function.update z t v) (x0' := Function.update x t v) (by simp)]
    rw [marg_congr _ B (z := Function.update z t v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _)]
  simp only [mix,sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum,full,← sum_mul,M.norm,one_mul]

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]


theorem getAdjust (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (side : G t = ∅ ∨ t ∉ ancestors G (R 3)) : Adjust G (R 3) t y := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  intro W inst dec M x
  let H : SetFormula (Fin n) := .sum (R 3) (.mul (.prob (R 3) ∅) (.prob {y} (R 3 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card W)) H t y := by
    intro N z
    have norm (w) : cond N.joint (R 3) ∅ w = marg N.joint (R 3) w := by
      rw [cond,union_empty,marg_empty,← N.doJoint_empty w,N.sum_doJoint hg,div_one]
    simp only [H,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,norm]
    have h' := fun w ne => rare hg N ta tb ya ab z w ne (fun L =>
      (eval_score hr L.joint z).symm.trans (hv _ L z))
    by_cases r : ∀ u v, N.cpt t u = N.cpt t v
    · exact mixRoot hg N tb yb r z h'
    have hn := side.resolve_left (fun e => r (fun u v => N.local_ _ _ _ (by simp [e])))
    obtain ⟨w,hw⟩ : ∃ w : Fin n → Fin (Fintype.card W), z t ≠ w t := by
      by_contra! ha
      apply r
      intro u v
      have e (a : Fin (Fintype.card W)) : a = z t := by
        simpa using (ha (Function.update z t a)).symm
      have one (p : Fin n → Fin (Fintype.card W)) : N.cpt t p (z t) = 1 := by
        rw [← N.norm t p,sum_eq_single_of_mem (z t) (mem_univ _)]
        exact fun a _ d => (d (e a)).elim
      funext a
      rw [e a,one,one]
    have eq := h' w hw
    simp only [noInfluence hg N hn] at eq
    exact eq
  have e := Relay.changeValid (fun _ => Fintype.equivFin W) h M x
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [SetFormula.eval_mul,SetFormula.eval_prob,cond,union_empty,k,div_one]

theorem sinkSep (hg : Acyclic G) (hb : t ∉ B) (hy : y ≠ t) (yb : y ∉ B)
    (ho : ∀ i, t ∉ G i) (h : Adjust G B t y) : DSep G {t} {y} B := by
  have n : t ∉ ancestors G {y} := by
    intro e
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp e
    exact hy ((mem_singleton.mp hi).symm.trans (no_out_reaches ho p))
  apply nullSep hg (L := univ) (fun _ _ => subset_univ _) (mem_univ _) (mem_univ _)
    (subset_univ _) hb
  intro V _ _ K f _ x
  let M := K.law
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
  rw [adjScore h yb hy K.law f x]
  have ee (w) : K.law.effect t y w = marg K.law.joint {y} w := noInfluence hg _ n _ _
  simp only [ee]
  have u := sumMargSet (fun w => M.joint w * f (w y)) (A := ∅) (B := B) (by simp) x
  rw [union_empty] at u
  have a := sumScore M.joint ∅ (notMem_empty y) f x
  rw [insert_empty_eq] at a
  rw [a,← u]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos M B z)
end

-- The two cuts together exclude descendants in a reduced binding.

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y m : Fin n} {B U : Finset (Fin n)}

theorem cutSub (G : Graph (Fin n)) (t : Fin n) : (under G {t}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootSub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i; unfold bar; split; exact empty_subset _; exact Subset.rfl

theorem ancSub {H : Graph (Fin n)} (h : H.Sub G) {U : Finset (Fin n)} :
    ancestors H U ⊆ ancestors G U := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub h p⟩

-- Combine the two moral graph colorings. Vertices lost on removing
-- arrows into t can reach t without meeting another seed.
theorem combineCuts {x : Fin n} {Z W : Finset (Fin n)}
    (a : DSep (under G {t}) {x} {t} Z) (b : DSep (bar G {t}) {x} {y} W)
    (tw : t = y ∨ t ∈ W) (tz : t ∉ Z) (xz : x ∉ Z) (zw : Z ⊆ insert y W)
    (same : {x} ∪ {t} ∪ Z = {x} ∪ {y} ∪ W) :
    DSep G {x} {y} W := by
  obtain ⟨P,px,pt,cl⟩ := ofSep a
  obtain ⟨Q,qx,qy,cr⟩ := ofSep b
  rw [← same] at cr
  let S := ({x} : Finset (Fin n)) ∪ {t} ∪ Z
  let L := ancestors (under G {t}) S
  let K := ancestors (bar G {t}) S
  have ht : t ∈ S := by simp [S]
  have inc : ancestors G S ⊆ L := ancCut (.inl ht)
  have outside (c) (hc : c ∈ ancestors G S) (hn : c ∉ K) : ¬ P c := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hc
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hn (ancSelf _ _ hj)).elim
    | @head c d e r ih =>
      by_cases ct : c = t
      · subst c; exact pt _ (mem_singleton_self _) tz
      by_cases dt : d = t
      · subst d
        have dl : t ∈ L := ancSelf _ _ ht
        have cn : c ∉ Z := fun v => hn (ancSelf _ _ (mem_union_right _ v))
        exact fun u => pt _ (mem_singleton_self _) tz ((cl t dl c
          (mem_insert_of_mem (by simp [under,ct,e])) t (mem_insert_self _ _) cn tz).mp u)
      have nd : d ∉ K := fun h => hn (paClosed _ _ h (by simp [bar,dt,e]))
      have dl : d ∈ L := inc (anc_iff_reaches.mpr ⟨_,hj,r⟩)
      have nz (i) (u : i ∉ K) : i ∉ Z := fun v => u (ancSelf _ _ (mem_union_right _ v))
      exact fun u => ih (anc_iff_reaches.mpr ⟨_,hj,r⟩) nd ((cl d dl c (mem_insert_of_mem (by simp [under,ct,e])) d
        (mem_insert_self _ _) (nz _ hn) (nz _ nd)).mp u)
  refine paintSep (L := ancestors G S) ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ (by rw [← same])
  · intro i hi nw
    obtain rfl := mem_singleton.mp hi
    exact ⟨px _ (mem_singleton_self _) xz,qx _ (mem_singleton_self _) nw⟩
  · exact fun j hj nw h => qy _ hj nw h.2
  intro c hc i hi j hj ni nj
  have sub (i) (hi : i ∈ insert c (G c)) (it : i ≠ t) : i ∈ insert c (under G {t} c) :=
    (mem_insert.mp hi).elim (fun e => mem_insert.mpr (.inl e))
      (fun e => mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [it]⟩))
  have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
      (ni : i ∉ W) (nj : j ∉ W) (u : P i ∧ Q i) : P j ∧ Q j := by
    have nt (i) (p : P i) : i ≠ t := by rintro rfl; exact pt _ (mem_singleton_self _) tz p
    have nz (i) (q : Q i) (nw : i ∉ W) : i ∉ Z := by
      intro h
      exact qy _ (mem_singleton.mpr ((mem_insert.mp (zw h)).resolve_right nw)) nw q
    have e (h : c ∉ Z) : P c :=
      (cl c (inc hc) i (sub i hi (nt i u.1)) c (mem_insert_self _ _) (nz i u.2 ni) h).mp u.1
    have ct : c ≠ t := by rintro rfl; exact pt _ (mem_singleton_self _) tz (e tz)
    have ck : c ∈ K := by
      by_contra h
      exact outside _ hc h (e (fun v => h (ancSelf _ _ (mem_union_right _ v))))
    have q := (cr c ck i (by simpa [bar,ct] using hi) j (by simpa [bar,ct] using hj) ni nj).mp u.2
    have jt : j ≠ t := by
      rintro rfl
      exact qy _ (mem_singleton.mpr (tw.resolve_right nj)) nj q
    exact ⟨(cl c (inc hc) i (sub i hi (nt i u.1)) j (sub j hj jt) (nz i u.2 ni) (nz j q nj)).mp u.1,q⟩
  exact ⟨step _ _ hi hj ni nj,step _ _ hj hi nj ni⟩

def Stuck (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ m ∈ B, ¬ DSep G {t} {m} (B.erase m) ∧ ¬ DSep G {m} {y} (B.erase m ∪ {t})

theorem noDesc (hg : Acyclic G) (ty : y ≠ t) (tb : t ∉ B) (yb : y ∉ B)
    (red : Stuck G t y B)
    (asink : Adjust (under G {t}) B t y) (aroot : Adjust (bar G {t}) B t y)
    (sep : DSep (under G {t}) {t} {y} B) : t ∉ ancestors G B := by
  classical
  intro e
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp e
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  let U := B.filter (Reaches G t)
  obtain ⟨d,hd,mx⟩ := U.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,p⟩⟩
  obtain ⟨db,td⟩ := mem_filter.mp hd
  have dt := ne_of_mem_of_not_mem db tb
  have nt : t ∉ B.erase d := fun h => tb (mem_of_mem_erase h)
  have rt := bar_reaches_from hg td
  have tip (i) (hi : i ∈ ancestors G ({d} ∪ {y} ∪ (B.erase d ∪ {t}))) (he : d ∈ G i) : False := by
    obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
    have z : r d < r j := (hr _ _ he).trans_le (rank_le_reaches hr u)
    rcases mem_union.mp hj with e|e
    · rcases mem_union.mp e with e|e
      · obtain rfl := mem_singleton.mp e
        exact (lt_irrefl _ z)
      · have lift (v) (p : Reaches G d v) : Reaches (bar G {t}) d v := by
          induction p with
          | refl => exact .refl
          | @tail k l w f ih =>
            have ne : l ≠ t := by
              intro heq
              exact reaches_asymm_of_ne hg td dt (heq ▸ w.tail f)
            exact ih.tail (by simp [bar,ne,f])
        rw [mem_singleton.mp e] at u
        exact noThrough (acyclic_subgraph hg (rootSub G t)) aroot tb ty yb db rt (lift _ (u.head he))
    · rcases mem_union.mp e with e|e
      · exact z.not_ge (mx _ (mem_filter.mpr ⟨mem_of_mem_erase e,td.trans (u.head he)⟩))
      · obtain rfl := mem_singleton.mp e
        exact z.not_ge (rank_le_reaches hr td)
  have leaf {J : Graph (Fin n)} (s : J.Sub G) (a : Adjust J B t y) :=
    adjustLeaf (acyclic_subgraph hg s) (m := d) (B := B.erase d)
      (by rwa [insert_erase db]) (by rwa [insert_erase db]) ty
      (notMem_erase _ _) dt nt (fun i hi h => tip i (ancSub s hi) (s _ h))
  have cut := (leaf (cutSub G t) asink).resolve_right (fun h =>
    (red d db).2 (uncutCond (by simp) h))
  rcases leaf (rootSub G t) aroot with h|h
  · apply (red d db).1
    exact (combineCuts cut.symm h.symm (.inl rfl) nt (notMem_erase _ _) (subset_insert _ _) rfl).symm
  apply (red d db).2
  apply DSep.symm
  refine combineCuts sep.symm h.symm (.inr (by simp)) tb yb ?_ ?_
  · intro i hi
    by_cases eq : i = d
    · simp [eq]
    exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨eq,hi⟩))
  · ext i; by_cases e : i = d
    · simp [e,db]
    · simp [e]; tauto
end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y m : Fin n} {B : Finset (Fin n)}

-- In a graph with no marginal association, every remaining covariate
-- must be an ancestor of one of the two endpoints. The marginal
-- separation then colors the covariate on exactly one side.
theorem emptyIfSep (hg : Acyclic G) (ty : y ≠ t) (tb : t ∉ B) (yb : y ∉ B)
    (red : Stuck G t y B) (adj : Adjust G B t y) (d : DSep G {t} {y} ∅) : B = ∅ := by
  classical
  let L := ancestors G ({t} ∪ {y} ∪ ∅)
  have tl : t ∈ L := ancSelf _ _ (by simp)
  have yl : y ∈ L := ancSelf _ _ (by simp)
  have bl : B ⊆ L := by
    by_contra hn
    obtain ⟨m,hm,ne⟩ := not_subset.mp hn
    obtain ⟨r,hr⟩ := hg
    have hg : Acyclic G := ⟨r,hr⟩
    obtain ⟨a,ha,mx⟩ := (B \ L).exists_max_image r ⟨_,mem_sdiff.mpr ⟨hm,ne⟩⟩
    obtain ⟨ab,al⟩ := mem_sdiff.mp ha
    have at' := ne_of_mem_of_not_mem ab tb
    apply (not_or.mpr (red a ab))
    refine adjustLeaf hg (by rwa [insert_erase ab]) (by rwa [insert_erase ab]) ty
      (notMem_erase _ _) at' (fun e => tb (mem_of_mem_erase e)) ?_
    intro i hi e
    obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
    have nj : j ∉ L := fun h => al (ancMon (singleton_subset_iff.mpr h)
      (anc_iff_reaches.mpr ⟨_,mem_singleton_self _,u.head e⟩))
    have jb : j ∈ B := by
      rcases mem_union.mp hj with h|h
      · rcases mem_union.mp h with h|h
        · rwa [mem_singleton.mp h]
        · exact (nj ((mem_singleton.mp h).symm ▸ yl)).elim
      rcases mem_union.mp h with h|h
      · exact mem_of_mem_erase h
      exact (nj ((mem_singleton.mp h).symm ▸ tl)).elim
    exact ((hr _ _ e).trans_le (rank_le_reaches hr u)).not_ge (mx _ (mem_sdiff.mpr ⟨jb,nj⟩))
  obtain ⟨P,pt,py,cl⟩ := ofSep d
  apply eq_empty_of_forall_notMem
  intro m hm
  by_cases h : P m
  · apply (red m hm).2
    refine paintSep (L := L) ⟨P,fun i hi _ => (mem_singleton.mp hi).symm ▸ h,
      fun i hi _ => py _ hi (notMem_empty _),fun k hk i hi j hj _ _ =>
        cl k hk i hi j hj (notMem_empty _) (notMem_empty _)⟩ ?_
    exact ancMon (union_subset (union_subset (singleton_subset_iff.mpr (bl hm))
      (singleton_subset_iff.mpr yl)) (union_subset ((erase_subset _ _).trans bl)
        (singleton_subset_iff.mpr tl)))
  apply (red m hm).1
  refine paintSep (L := L) ⟨P,fun i hi _ => pt _ hi (notMem_empty _),
    fun i hi _ => by rwa [mem_singleton.mp hi],fun k hk i hi j hj _ _ =>
      cl k hk i hi j hj (notMem_empty _) (notMem_empty _)⟩ ?_
  exact ancMon (union_subset (union_subset (singleton_subset_iff.mpr tl)
    (singleton_subset_iff.mpr (bl hm))) ((erase_subset _ _).trans bl))

theorem keepStuck (hg : Acyclic G) (red : Stuck G t y B) (nd : t ∉ ancestors G B) :
    Stuck (under G {t}) t y B := by
  intro m hm
  refine ⟨fun h => (red m hm).1 (uncutTreatment hg ?_ h),
    fun h => (red m hm).2 (uncutCond (by simp) h)⟩
  rwa [singleton_union,insert_erase hm]
end

-- For binary T, compare the nested formula with adjustment. If the
-- observational conditional differs from the effect, the conditional
-- probability of treatment given A has zero variance. Polynomial
-- interpolation then gives independence of A and T on the graph.

section
open Binary Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {t y a : ι} {A B : Finset ι}

theorem blendBit (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (w : ι → Fin 2) :
    (1 - marg M.joint {t} w) * (∑ v, cond M.joint B {t} (Function.update w t v) *
       cond M.joint {t} A (Function.update w t v)) =
    (cond M.joint {t} A w - marg M.joint {t} w) * cond M.joint B {t} w +
    (1 - cond M.joint {t} A w) * marg M.joint B w := by
  let u := Function.update w t (flipBit (w t))
  have two (k : (ι → Fin 2) → ℝ) : ∑ v, k (Function.update w t v) = k w + k u := by
    rw [Fin.sum_univ_two]
    have e := Function.update_eq_self t w
    unfold u
    rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (w t) with h|h <;>
      rw [h] at e ⊢ <;> simp [flipBit,e,add_comm]
  have h := sum_cond_one M.joint ta w (pos M A w)
  have n := sum_marg_insert M.joint (notMem_empty t) w
  have b := sum_marg_insert M.joint tb w
  rw [two (cond M.joint {t} A)] at h
  rw [two (marg M.joint _),insert_empty_eq,marg_empty,← M.doJoint_empty w,M.sum_doJoint hg,M.doJoint_empty] at n
  rw [two (marg M.joint _)] at b
  have fac (z) : marg M.joint (insert t B) z = marg M.joint {t} z * cond M.joint B {t} z := by
    rw [cond,union_comm B,singleton_union,mul_div_cancel₀ _ (massPos _ _ _)]
  rw [fac,fac] at b
  rw [two (fun z => cond M.joint B {t} z * cond M.joint {t} A z)]
  rw [← b,show cond M.joint {t} A u = 1 - cond M.joint {t} A w from by linarith only [h],
      show marg M.joint {t} u = 1 - marg M.joint {t} w from by linarith only [n]]
  ring

theorem matchBit (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (yb : y ∉ B) (ab : Disjoint A B) (adj : Adjust G B t y) (z : ι → Fin 2) :
    (1 - marg M.joint {t} z) *
      (∑ w ∈ off B z, cond M.joint A {t} w * (cond M.joint {y} (B ∪ {t}) w *
        (∑ v, cond M.joint B {t} (Function.update w t v) *
              cond M.joint {t} A (Function.update w t v)))) =
    cond M.joint A {t} z *
      ((cond M.joint {t} A z - marg M.joint {t} z) * cond M.joint {y} {t} z +
        (1 - cond M.joint {t} A z) * M.effect t y z) := by
  rw [← total M (disjoint_singleton_right.mpr yb) (disjoint_singleton_right.mpr tb),
    ← adj _ M z,mul_sum,mul_sum,mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := blendBit hg M ta tb w
  have f := fixed_off (disjoint_union_right.mpr
    ⟨ab.symm,disjoint_singleton_right.mpr tb⟩) hw
  have g := fixed_off (disjoint_singleton_right.mpr tb) hw
  rw [cond_congr _ _ _ f,← marg_congr M.joint _ g]
  rw [cond_congr M.joint {t} A (fixed_off (disjoint_union_right.mpr
    ⟨disjoint_singleton_right.mpr tb,ab.symm⟩) hw)] at e
  rw [mul_left_comm, mul_left_comm (1 - _),e]
  ring

theorem posteriorFlat (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (tb : t ∉ B)
    (ya : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B) (adj : Adjust G B t y) (x : ι → Fin 2)
    (valid : score M.joint t y A B x = M.effect t y x)
    (bias : cond M.joint {y} {t} x ≠ M.effect t y x) :
    ∀ z ∈ off A x, marg M.joint (A ∪ {t}) z = marg M.joint A z * marg M.joint {t} x := by
  let p := marg M.joint {t} x
  let L := off A x
  let f (z) := cond M.joint {t} A z
  let g (z) := cond M.joint A {t} z
  let m (z) := marg M.joint A z
  let o := cond M.joint {y} {t} x
  let d := M.effect t y x
  have eq : (1-p)*d = ∑ z ∈ L, g z * ((f z-p)*o+(1-f z)*d) := by
    dsimp only [d,o,p]
    conv_lhs => rw [← valid, score,splitSum ab,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have ht := fixed_off (disjoint_singleton_right.mpr ta) hz
    have hy := fixed_off (disjoint_singleton_right.mpr ya) hz
    have e := matchBit hg M ta tb yb ab adj z
    rw [marg_congr M.joint _ ht, cond_congr M.joint {y} {t}
      (fixed_off (disjoint_union_right.mpr
        ⟨disjoint_singleton_right.mpr ya,disjoint_singleton_right.mpr ta⟩) hz),
      Model.effect,M.doJoint_congr _ ht,marg_congr _ {y} hy] at e
    exact e
  have g1 : ∑ z ∈ L, g z = 1 := weights_one M (disjoint_singleton_right.mpr ta) x
  have m1 : ∑ z ∈ L, m z = 1 := by
    have e := sumMargSet M.joint (B := A) (A := ∅) (by simp) x
    rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint hg,M.doJoint_empty] at e
    exact e
  have q : ∑ z ∈ L, g z * f z = p := by
    have u (z) : g z * ((f z-p)*o+(1-f z)*d) =
        g z * f z * (o-d) + g z * (d-p*o) := by ring
    simp only [u,sum_add_distrib,← sum_mul,g1] at eq
    apply mul_right_cancel₀ (sub_ne_zero.mpr (show o ≠ d from bias))
    linarith only [eq]
  have bay (z) (hz : z ∈ L) : m z * f z = g z * p := by
    unfold m f g p
    rw [cond,cond,union_comm {t},marg_congr M.joint {t}
      (fixed_off (disjoint_singleton_right.mpr ta) hz),
      mul_div_cancel₀ _ (massPos _ _ _),div_mul_cancel₀ _ (massPos _ _ _)]
  have zero : ∑ z ∈ L, m z * (f z - p)^2 = 0 := by
    have u (z) (hz : z ∈ L) : m z * (f z - p)^2 =
        g z * f z * p - g z * (2*p^2) + m z * p^2 := by
      rw [show m z * (f z - p)^2 = m z*f z * (f z-2*p) + m z*p^2 by ring,bay _ hz]
      ring
    rw [sum_congr rfl u,sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,← sum_mul,
      q,g1,m1]
    ring
  intro z hz
  have h := (sum_eq_zero_iff_of_nonneg (s := L)
    (f := fun w => m w * (f w - p)^2) (fun w _ => mul_nonneg (pos M A w).le (sq_nonneg _))).mp zero z hz
  have e := sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (massPos _ _ _)))
  change f z = p at e
  unfold f cond at e
  rw [union_comm {t},div_eq_iff (massPos _ _ _)] at e
  rw [e,mul_comm]

theorem posteriorCross (hg : Acyclic G) (M : Net G) (ta : t ∉ A) (ha : a ∈ A)
    (flat : ∀ z ∈ off A (nil ι), marg M.joint (A ∪ {t}) z =
      marg M.joint A z * marg M.joint {t} (nil ι)) : cross M.joint ∅ a t = 0 := by
  let x := nil ι
  have dis : Disjoint (A.erase a) ({a} ∪ {t}) :=
    disjoint_union_right.mpr ⟨by simp, disjoint_singleton_right.mpr
      (fun e => ta (mem_of_mem_erase e))⟩
  have e := sumMargSet M.joint dis x
  have u := sumMargSet M.joint (B := A.erase a) (A := {a}) (by simp) x
  have k : A.erase a ∪ {a} = A := by rw [union_comm,singleton_union,insert_erase ha]
  rw [← union_assoc,k] at e
  rw [k] at u
  have z : marg M.joint ({a} ∪ {t}) x = marg M.joint {a} x * marg M.joint {t} x := by
    rw [← e,← u,sum_mul]
    refine sum_congr rfl fun w hw => flat w ?_
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hw).2 i
      (fun h => hi (mem_of_mem_erase h))⟩
  have n : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hg]
  rw [singleton_union] at z
  unfold cross mass
  simp only [insert_empty_eq,show nil ι = (fun _ : ι => (0 : Fin 2)) from rfl] at *
  change marg M.joint (insert a {t}) x * marg M.joint ∅ x -
    marg M.joint {a} x * marg M.joint {t} x = 0
  rw [n,mul_one,z,sub_self]
end

section
open Binary Lines
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- The selection witness of SetTools.noObsBias is at the all-zero cell.
theorem noBiasCell (hG : Acyclic G) (hy : y ≠ t)
    (hv : ∀ (M : Model G fun _ => Fin 2),
      cond M.joint {y} {t} (nil _) = M.effect t y (nil _)) :
    DSep (under G {t}) {t} {y} ∅ := by
  by_contra hn
  let K := under G {t}
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hk := acyclic_subgraph hG hK
  have ho (i) : t ∉ K i := by simp [K, under]
  obtain ⟨q,ht,hq⟩ := common_source_of_not_sep_empty K t y hn
  have hp := selectMoment_of_source K hk t y q hy ho ht hq
  let x : Fin n → Fin 2 := fun _ => 0
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  let M := selecting K t 1 h1
  have h := hv (M.lift hK)
  change cond M.joint {y} {t} x = M.effect t y x at h
  have heff : M.effect t y x = 1/2 := by
    change marg (M.doJoint {t} x) {y} x = _
    have he : M.doJoint {t} x = (signalModel K t).doJoint {t} x :=
      funext fun w => selecting_do K t 1 h1 x w
    rw [he]
    change marg (doAt K t 0) {y} x = _
    rw [do_single K t hk 0 y hy, firstMoment_zero K hk]
    ring
  have he (v : Fin 2) :
      marg M.joint (insert y {t}) (Function.update x y v) =
      (1 / 2) * ((1 + bitSign v * (1 * selectMoment K t y)) / 2) := by
    rw [Finset.pair_comm, selectedMarg K t 1 h1 _ _ (by simp [Function.update_of_ne hy.symm, x])]
    simp only [mem_singleton, forall_eq]
    rw [selectedOdds K t hk 1 y hy, Function.update_self]
  have hmass := sum_marg_insert M.joint (show y ∉ ({t} : Finset _) by simp [hy]) x
  simp only [Fin.sum_univ_two, he] at hmass
  have hz := he 0
  rw [show Function.update x y 0 = x from Function.update_eq_self _ _] at hz
  rw [heff, cond, singleton_union, hz, ← hmass] at h
  norm_num [bitSign] at h
  have hd : (1 / 2 : ℝ) * ((1 + -selectMoment K t y) / 2) +
      1 / 2 * ((1 + selectMoment K t y) / 2) = 1 / 2 := by ring
  rw [hd] at h
  linarith

theorem biasedIndependent (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (adj : Adjust G (R 3) t y)
    (bias : ¬ DSep (under G {t}) {t} {y} ∅) : DSep G (R 2) {t} ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let x := nil (Fin n)
  obtain ⟨M,hM⟩ : ∃ M : Net G, cond M.joint {y} {t} x ≠ M.effect t y x := by
    by_contra! h
    exact bias (noBiasCell hg ty.symm h)
  apply complete hg
  intro a ha j hj N
  rw [mem_singleton.mp hj]
  let effectLine (s : ℝ) := marg (fun z : Fin n → Fin 2 =>
    if ∀ i ∈ ({t} : Finset (Fin n)), z i = x i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i z (z i)) (N.cpt i z (z i)) else 0) {y} x
  have hp : Poly effectLine := by
    unfold effectLine marg
    apply sumP _ (fun z s =>
      if ∀ i ∈ ({t} : Finset (Fin n)), z i = x i then
        ∏ i ∈ univ \ {t}, blend s (M.cpt i z (z i)) (N.cpt i z (z i)) else 0)
    intro z _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i z (z i)) (N.cpt i z (z i))) (fun _ _ => linear _ _)
    exact const _
  have e (s hs he) : effectLine s = (along M N s hs he).effect t y x := by
    unfold effectLine Model.effect Model.doJoint
    simp only [mem_singleton, forall_eq, along]
  have z := splitZero ((margPoly M N ({y} ∪ {t}) x).sub (hp.mul (margPoly M N {t} x)))
    (crossPoly M N ∅ a t) (by
      intro s hs he
      let L := along M N s hs he
      by_cases h : cond L.joint {y} {t} x = L.effect t y x
      · left
        rw [cond,div_eq_iff (massPos _ _ _)] at h
        rw [e s hs he]
        exact sub_eq_zero.mpr h
      right
      have v := hv (fun _ => 2) L x
      rw [eval_score hr] at v
      exact posteriorCross hg L ta ha (posteriorFlat hg L ta tb ya yb ab adj x v h))
  have u : line M N 0 = M.joint := by funext w; simp [line,blend,Model.joint]
  have v : line M N 1 = N.joint := by funext w; simp [line,blend,Model.joint]
  have w : effectLine 0 = M.effect t y x := by
    unfold effectLine Model.effect Model.doJoint
    simp [blend]
  rw [u,v,w] at z
  exact z.resolve_left (fun a => hM (by rw [cond,div_eq_iff (massPos _ _ _)]; exact sub_eq_zero.mp a))
end

-- Remove a variable from B, preserving the value with both bindings
-- of the treatment. Then use induction on the size of B.

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {v t y : ι}

-- The values of t in the two factors may differ. Independence of v
-- from t given B makes the conditional of v the same in both.
theorem erasePair (hg : Acyclic G) (M : Model G V)
    (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G {t} {v} B ∨ DSep G {y} {v} (B ∪ {t}))
    (z : ∀ i, V i) (u : V t) :
    (∑ c, cond M.joint {y} (insert v (B ∪ {t})) (Function.update z v c) *
       cond M.joint (insert v B) {t} (Function.update (Function.update z t u) v c)) =
    cond M.joint {y} (B ∪ {t}) z * cond M.joint B {t} (Function.update z t u) := by
  have hc : v ∉ B ∪ {t} := by simp [hb,ht]
  rcases hd with h|h
  · have eq (w : ∀ i, V i) :
        cond M.joint (insert v B) {t} (Function.update w t u) =
        cond M.joint B {t} (Function.update w t u) * cond M.joint {v} (B ∪ {t}) w := by
      rw [← singleton_union,condChain,union_comm B,markov hg M h.symm,
        markov hg M h.symm,condEq M.joint (show t ∉ {v} ∪ B from by simp [Ne.symm ht,tb])]
    have k (w : ∀ i, V i) : cond M.joint {y} (insert v (B ∪ {t})) w *
          cond M.joint (insert v B) {t} (Function.update w t u) =
          cond M.joint (insert v {y}) (B ∪ {t}) w * cond M.joint B {t} (Function.update w t u) := by
      rw [eq,← singleton_union,← singleton_union,union_comm {v} {y},condChain]; ring
    have e (c : V v) :
        cond M.joint {y} (insert v (B ∪ {t})) (Function.update z v c) *
          cond M.joint (insert v B) {t} (Function.update (Function.update z t u) v c) =
          cond M.joint (insert v {y}) (B ∪ {t}) (Function.update z v c) *
            cond M.joint B {t} (Function.update z t u) := by
      rw [Function.update_comm (Ne.symm ht),k,Function.update_comm ht,condEq M.joint hc]
    simp only [e,← sum_mul,sumCond M (show v ∉ {y} ∪ (B ∪ {t}) by simp [hy,hb,ht])]
  · have e (w : ∀ i, V i) :
        cond M.joint {y} (insert v (B ∪ {t})) w = cond M.joint {y} (B ∪ {t}) w := by
      rw [← singleton_union,markov hg M h]
    simp only [e,condEq M.joint (show v ∉ {y} ∪ (B ∪ {t}) by simp [hy,hb,ht]),
      ← mul_sum,sumCond M hc]

theorem dropScore (hg : Acyclic G) (M : Model G V)
    (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (tb : t ∉ B)
    (hd : DSep G {t} {v} B ∨ DSep G {y} {v} (B ∪ {t})) (x : ∀ i, V i) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  unfold score
  rw [union_insert,sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_union,condEq M.joint (show v ∉ A ∪ {t} by simp [ht,ha]) z,
    Function.update_comm ht,condEq M.joint (show v ∉ {t} ∪ A by simp [ht,ha]),← mul_sum]
  congr 1
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul,erasePair hg M hb ht hy tb hd]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {t} {v} (R 3 \ {v}) ∨ DSep G {y} {v} ((R 3 \ {v}) ∪ {t}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D,union_comm (R 3 \ {v}) {t}, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h3,h4]

theorem reduced (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Stuck G t y (R 3)) :
    C.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sub {J : Graph (Fin n)} (s : J.Sub G) : SetFormula.ValidAll J (F.bindSets R) t y :=
    fun card => SetFormula.Valid.anti s (hv card)
  have ho (i) : t ∉ under G {t} i := by simp [under]
  have n : t ∉ ancestors (under G {t}) (R 3) := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    exact tb (no_out_reaches ho p ▸ hi)
  have hk := acyclic_subgraph hg (cutSub G t)
  have sink := getAdjust hk hr (sub (cutSub G t)) (.inr n)
  have root := getAdjust (acyclic_subgraph hg (rootSub G t)) hr (sub (rootSub G t))
    (.inl (by simp [bar]))
  have sep := sinkSep hk tb ty.symm yb ho sink
  have nd := noDesc hg ty.symm tb yb red sink root sep
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  by_cases h : DSep (under G {t}) {t} {y} ∅
  · have e := emptyIfSep hk ty.symm tb yb (keepStuck hg red nd) sink h
    exact .inl ⟨h,.inl (by rw [e]; exact sepEmpty _ _ _)⟩
  exact .inr ⟨biasedIndependent hg hr hv (getAdjust hg hr hv (.inr nd)) h,nd,sep⟩

-- Only removals from B are needed.
theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hg R t y hr hv
  change Crit.Pruned C D G R
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases h : Stuck G t y (R 3)
    · exact .base _ (reduced hg hr hv h)
    unfold Stuck at h
    push Not at h
    obtain ⟨v,hvB,hh⟩ := h
    have hd : DSep G {t} {v} (R 3 \ {v}) ∨ DSep G {y} {v} ((R 3 \ {v}) ∪ {t}) := by
      rw [← erase_eq]
      by_cases d : DSep G {t} {v} ((R 3).erase v)
      · exact .inl d
      exact .inr (hh d).symm
    apply Crit.Pruned.step R 1 v hvB ((dropB_iff G hr v).mpr hd)
    have r := removed hr 1 v
    have a : remove R 1 v 2 = R 2 := by
      change Function.update R 3 (R 3 \ {v}) 2 = _
      rw [Function.update_of_ne (by decide)]
    have b : remove R 1 v 3 = R 3 \ {v} := by
      change Function.update R 3 (R 3 \ {v}) 3 = _
      rw [Function.update_self]
    refine ih _ ?_ _ r ?_ rfl
    · rw [b,← erase_eq]
      exact (card_erase_lt_of_mem hvB).trans_eq hm
    intro card M x
    obtain ⟨_,_,tb,_,yb,ab⟩ := apart hr
    rw [← hv card M x,eval_score hr,eval_score r,a,b]
    have e := dropScore hg M (disjoint_left.mp ab.symm hvB)
      (by simp : v ∉ R 3 \ {v}) (ne_of_mem_of_not_mem hvB tb)
      (ne_of_mem_of_not_mem hvB yb) (by simp [tb]) hd x
    rw [← erase_eq,insert_erase hvB,erase_eq] at e
    exact e.symm
end

end IdTheory.Discovered.Shape38

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape38.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape38.C IdTheory.Discovered.Shape38.D) :=
  IdTheory.Discovered.Shape38.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape38.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape38.C IdTheory.Discovered.Shape38.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape38.necessary

#print axioms IdTheory.Discovered.Shape38.necessary
