import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape15

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (¬(T ∈ An(A) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {B} | {A} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G[under B]) ∧ ({T} ⊥ {Y} | {A} in G[bar B,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {T} in G[bar T])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2, 0])) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [3] [2]) (.and (.dsep ⟨[], [3]⟩ [3] [1] [2, 0]) (.and (.dsep ⟨[3, 0], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [2] [1] [0])))))))))


/- The projection is used through two relations. D is a directed path with
   hidden interior. U is a pair of such paths from a common hidden source.
   We prove cuts directly in the original graph. In the opposite direction,
   we realize small sets of transmissions by separate Boolean coordinates
   and take a limit of positive models. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
noncomputable section

abbrev R := Fin 4
structure Net (n : ℕ) where
  g : Graph (Fin n)
  r : R → Fin n
  inj : Function.Injective r
  rank : Fin n → ℕ
  lt : ∀ i, ∀ j ∈ g i, rank j < rank i

namespace Net
variable {n : ℕ} (N : Net n)
def Hidden (v : Fin n) := ¬ ∃ i, N.r i = v

inductive Feed : Fin n → Fin n → Prop
| edge {s v} (h : s ∈ N.g v) : Feed s v
| step {s u v} (h : s ∈ N.g u) (h' : N.Hidden u) (p : Feed u v) : Feed s v

def D (i j : R) := N.Feed (N.r i) (N.r j)
def U (i j : R) := ∃ v, N.Hidden v ∧ N.Feed v (N.r i) ∧ N.Feed v (N.r j)

theorem before {s v} (h : N.Feed s v) : N.rank s < N.rank v := by
  induction h with
  | edge h => exact N.lt _ _ h
  | step h _ _ ih => exact lt_trans (N.lt _ _ h) ih

theorem last {s v} (h : N.Feed s v) :
    ∃ u ∈ N.g v, u = s ∨ N.Hidden u ∧ N.Feed s u := by
  induction h with
  | edge h => exact ⟨_, h, Or.inl rfl⟩
  | step h h' _ ih =>
    obtain ⟨w, hw, rfl | ⟨hh,hp⟩⟩ := ih
    · exact ⟨_, hw, .inr ⟨h', .edge h⟩⟩
    · exact ⟨_, hw, .inr ⟨hh, .step h h' hp⟩⟩

theorem active {S : Finset (Fin n)} (v : Fin n) (h : v ∈ S) :
    v ∈ ancestors N.g S := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact mem_union_left _ ih

theorem closed (S : Finset (Fin n)) :
    addParents N.g (ancestors N.g S) = ancestors N.g S := by
  have step (k : ℕ) :
      let A := (addParents N.g)^[k] S
      addParents N.g A = A ∨ k ≤ A.card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      dsimp only at ih ⊢
      rcases ih with e | e
      · rw [e]; exact Or.inl e
      by_cases q : addParents N.g ((addParents N.g)^[k] S) = (addParents N.g)^[k] S
      · rw [q]; exact Or.inl q
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt e (card_lt_card
        ⟨fun _ h => mem_union_left _ h, fun a => q (Subset.antisymm a (fun _ h => mem_union_left _ h))⟩)))
  rcases step (Fintype.card (Fin n)) with e | e
  · exact e
  · change Fintype.card (Fin n) ≤ (ancestors N.g S).card at e
    have t := eq_univ_of_card _ (le_antisymm (card_le_univ _) e)
    rw [t]; simp [addParents]

theorem ancD {i j} (h : N.D i j) : N.r i ∈ ancestors N.g {N.r j} := by
  have p {u v} (e : u ∈ N.g v) (hv : v ∈ ancestors N.g {N.r j}) :
      u ∈ ancestors N.g {N.r j} := by
    rw [← N.closed {N.r j}]
    simp only [addParents, mem_union, mem_filter]; exact Or.inr ⟨mem_univ _, v, hv, e⟩
  suffices ∀ s v, N.Feed s v → v ∈ ancestors N.g {N.r j} → s ∈ ancestors N.g {N.r j} from
    this _ _ h (N.active _ (mem_singleton_self _))
  intro s v e
  induction e with
  | edge e => exact p e
  | step e _ _ ih => exact fun a => p e (ih a)

-- A label at a hidden node records a downstream role with no intervening role.
def Label (B A : Finset R) (v : Fin n) (i : R) :=
  i ∈ A ∧ (N.r i = v ∨ N.Hidden v ∧ i ∉ B ∧ N.Feed v (N.r i))

def cutGraph (B L : Finset R) := under (bar N.g (B.image N.r)) (L.image N.r)

theorem transfer {B L A : Finset R} {col : R → Bool} {Z : Finset R}
    (cl : ∀ i j, i ≠ j → i ∉ L → j ∉ B → j ∈ A → N.D i j →
      i ∈ A ∧ (i ∉ Z → col i = col j))
    {v w j} (e : v ∈ N.cutGraph B L w) (h : N.Label B A w j) :
    ∃ i, N.Label B A v i ∧ (v ∉ Z.image N.r → col i = col j) := by
  rw [cutGraph, under, mem_sdiff, bar] at e
  split at e
  next => exact False.elim (notMem_empty _ e.1)
  next wn =>
    obtain ⟨hj,H⟩ := h
    have t : j ∉ B ∧ N.Feed v (N.r j) := by
      rcases H with rfl | ⟨hw,hb,hp⟩
      · exact ⟨fun a => wn (mem_image_of_mem _ a), .edge e.1⟩
      · exact ⟨hb, .step e.1 hw hp⟩
    by_cases hh : N.Hidden v
    · exact ⟨j, ⟨hj,.inr ⟨hh,t⟩⟩,fun _ => rfl⟩
    unfold Hidden at hh
    obtain ⟨i,rfl⟩ := not_not.mp hh
    have ne : i ≠ j := by
      rintro rfl
      exact (lt_irrefl _) (N.before t.2)
    obtain ⟨a,b⟩ := cl i j ne (fun a => e.2 (mem_image_of_mem _ a)) t.1 hj t.2
    exact ⟨i,⟨a,.inl rfl⟩,fun z => b (fun q => z (mem_image_of_mem _ q))⟩

theorem propagate {B L A : Finset R} {col : R → Bool} {Z : Finset R}
    (cl : ∀ i j, i ≠ j → i ∉ L → j ∉ B → j ∈ A → N.D i j →
      i ∈ A ∧ (i ∉ Z → col i = col j))
    {S : Finset (Fin n)} (h : ∀ v ∈ S, ∃ i, N.Label B A v i) :
    ∀ v ∈ ancestors (N.cutGraph B L) S, ∃ i, N.Label B A v i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with hv | hv
    · exact ih _ hv
    simp only [mem_filter] at hv; obtain ⟨_,w,hw,e⟩ := hv
    obtain ⟨_,t⟩ := ih w hw
    obtain ⟨i,a,_⟩ := N.transfer cl e t
    exact ⟨i,a⟩

theorem noAnc (i j : R) (A : Finset R) (hi : i ∉ A) (hj : j ∈ A)
    (cl : ∀ u v, u ≠ v → v ∈ A → N.D u v → u ∈ A) :
    N.r i ∉ ancestors N.g {N.r j} := by
  intro h
  have p := N.propagate (B := ∅) (L := ∅) (A := A) (Z := ∅) (col := fun _ => false)
    (fun u v ne _ _ a e => ⟨cl u v ne a e, fun _ => rfl⟩)
    (S := {N.r j}) (by simp only [mem_singleton]; rintro _ rfl; exact ⟨j,hj,.inl rfl⟩)
  simp only [cutGraph, image_empty, bar_empty, under_empty] at p
  obtain ⟨k,a,e | ⟨t,_⟩⟩ := p _ h
  · exact hi (N.inj e ▸ a)
  · exact t ⟨i,rfl⟩

-- A contains the query roles and is closed under active incoming paths.
-- The color of a conditioned role stands for the common color of its
-- parents. Every moral step outside Z then preserves color.
theorem separate (x y : R) (Z B L A : Finset R) (col : R → Bool)
    (baseH : x ∈ A ∧ y ∈ A ∧ Z ⊆ A ∧ col x ≠ col y)
    (cl : ∀ i j, i ≠ j → i ∉ L → j ∉ B → j ∈ A → N.D i j →
      i ∈ A ∧ (i ∉ Z → col i = col j))
    (bi : ∀ i j, i ≠ j → i ∉ B → j ∉ B → i ∈ A → j ∈ A → N.U i j → col i = col j) :
    DSep (N.cutGraph B L) {N.r x} {N.r y} (Z.image N.r) := by
  have dir (a b : R) (ha : a ∈ A) (hb : b ∈ A) (hne : col a ≠ col b) :
      DSepDir (N.cutGraph B L) {N.r a} {N.r b} (Z.image N.r) := by
    let S := ({N.r a} ∪ {N.r b} ∪ Z.image N.r : Finset _)
    have allA := N.propagate cl (S := S) (by
      intro v hv
      simp only [S, mem_union, mem_singleton, mem_image] at hv
      rcases hv with (rfl | rfl) | ⟨k,hk,rfl⟩
      · exact ⟨a,ha,.inl rfl⟩
      · exact ⟨b,hb,.inl rfl⟩
      · exact ⟨k,baseH.2.2.1 hk,.inl rfl⟩)
    have unique {v i j} (p : N.Label B A v i) (q : N.Label B A v j) :
        col i = col j := by
      by_cases e : i = j
      · rw [e]
      rcases p with ⟨ai,hi | ⟨ti,bi',pi⟩⟩ <;> rcases q with ⟨aj,hj | ⟨tj,bj,pj⟩⟩
      · exact (e (N.inj (hi.trans hj.symm))).elim
      · exact (tj ⟨_,hi⟩).elim
      · exact (ti ⟨_,hj⟩).elim
      · exact bi i j e bi' bj ai aj ⟨v,ti,pi,pj⟩
    have up {v w i j} (p : N.Label B A v i) (q : N.Label B A w j)
        (h : v ∉ Z.image N.r) (e : v ∈ N.cutGraph B L w) : col i = col j := by
      obtain ⟨_,t,u⟩ := N.transfer cl e q
      exact (unique p t).trans (u h)
    have reach (k : ℕ) :
        ∀ v ∈ (addNeighbours (N.cutGraph B L) (ancestors (N.cutGraph B L) S)
          (Z.image N.r))^[k] ({N.r a} \ Z.image N.r),
        v ∉ Z.image N.r ∧ ∀ i, N.Label B A v i → col i = col a := by
      induction k with
      | zero =>
        intro v hv
        obtain ⟨h,z⟩ := mem_sdiff.mp hv
        rw [mem_singleton] at h
        exact ⟨z,fun _ p => unique p ⟨ha,.inl h.symm⟩⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        intro v hv
        simp only [addNeighbours, mem_union, mem_filter] at hv
        rcases hv with h | ⟨_,z,w,hw,aw,_,e⟩
        · exact ih v h
        obtain ⟨j,q⟩ := allA _ aw
        obtain ⟨zw,hj⟩ := ih _ hw
        refine ⟨z,fun i p => Eq.trans ?_ (hj j q)⟩
        rcases e with e | e | ⟨u,au,ew,ev⟩
        · exact up p q z e
        · exact (up q p zw e).symm
        obtain ⟨l,t⟩ := allA _ au
        exact (up p t z ev).trans (up q t zw ew).symm
    apply disjoint_left.mpr
    intro v hv hv'
    exact hne (reach _ v hv |>.2 b ⟨hb,.inl (mem_singleton.mp (mem_sdiff.mp hv').1).symm⟩).symm
  exact ⟨dir x y baseH.1 baseH.2.1 baseH.2.2.2, dir y x baseH.2.1 baseH.1 baseH.2.2.2.symm⟩

end Net
end

noncomputable section
namespace Net
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} (N : Net n)

def Absent (P : R → R → Prop) : List (R × R) → Prop
| [] => True
| e::es => ¬ P e.1 e.2 ∧ Absent P es

theorem noEdge {P : R → R → Prop} {l : List (R × R)}
    (h : Absent P l) {i j} (e : (i,j) ∈ l) : ¬ P i j := by
  induction l with
  | nil => cases e
  | cons a l ih =>
    rw [Absent] at h
    rcases List.mem_cons.mp e with rfl | e
    · exact h.1
    · exact ih h.2 e

-- The lists ds and us certify which D and U connections are absent.
-- The remaining checks involve just the role sets and colors.
theorem fromCut (x y : R) (Z B L A O : Finset R) (ds us : List (R × R))
    (hd : Absent N.D ds) (hu : Absent N.U us)
    (baseH : x ∈ A ∧ y ∈ A ∧ Z ⊆ A ∧ x ∉ O ∧ y ∈ O)
    (cl : ∀ i j : R, i ≠ j → i ∉ L → j ∉ B → j ∈ A → (i,j) ∈ ds ∨
      (i ∈ A ∧ (i ∉ Z → decide (i ∈ O) = decide (j ∈ O))))
    (bi : ∀ i j : R, i ≠ j → i ∉ B → j ∉ B → i ∈ A → j ∈ A →
      (i,j) ∈ us ∨ (j,i) ∈ us ∨ decide (i ∈ O) = decide (j ∈ O)) :
    DSep (N.cutGraph B L) {N.r x} {N.r y} (Z.image N.r) := by
  apply N.separate x y Z B L A (fun i => decide (i ∈ O))
  · exact ⟨baseH.1,baseH.2.1,baseH.2.2.1,by simp [baseH.2.2.2.1,baseH.2.2.2.2]⟩
  · intro i j h l b a d
    exact (cl i j h l b a).resolve_left fun e => noEdge hd e d
  · intro i j h l b a c u
    rcases bi i j h l b a c with e|e|e
    · exact (noEdge hu e u).elim
    · obtain ⟨v,hv,p,q⟩ := u
      exact (noEdge hu e ⟨v,hv,q,p⟩).elim
    · exact e

theorem fromAnc (x y : R) (A : Finset R) (ds : List (R × R))
    (hd : Absent N.D ds) (h : x ∉ A ∧ y ∈ A)
    (cl : ∀ i j : R, i ≠ j → j ∈ A → (i,j) ∈ ds ∨ i ∈ A) :
    N.r x ∉ ancestors N.g {N.r y} :=
  N.noAnc x y A h.1 h.2 fun i j ne a d => (cl i j ne a).resolve_left fun e => noEdge hd e d

theorem cut0 (d01 : ¬ N.D 0 1) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (u01 : ¬ N.U 0 1) (u12 : ¬ N.U 1 2) (u13 : ¬ N.U 1 3) :
    DSep N.g {N.r 0} {N.r 1} {N.r 2,N.r 3} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2,3} ∅ ∅ {0,1,2,3} {1} [(0,1),(1,0),(1,2),(1,3)] [(0,1),(1,2),(1,3)]
      ⟨d01, d10, d12, d13, trivial⟩ ⟨u01, u12, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut1 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (u01 : ¬ N.U 0 1) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) :
    DSep N.g {N.r 0} {N.r 1} {N.r 2,N.r 3} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2,3} ∅ ∅ {0,1,2,3} {1,2,3} [(0,1),(0,2),(0,3),(1,0)] [(0,1),(0,2),(0,3)]
      ⟨d01, d02, d03, d10, trivial⟩ ⟨u01, u02, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut2 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (u01 : ¬ N.U 0 1) (u03 : ¬ N.U 0 3) (u12 : ¬ N.U 1 2) (u23 : ¬ N.U 2 3) :
    DSep N.g {N.r 0} {N.r 1} {N.r 2,N.r 3} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2,3} ∅ ∅ {0,1,2,3} {1,3} [(0,1),(0,3),(1,0),(1,2)] [(0,1),(0,3),(1,2),(2,3)]
      ⟨d01, d03, d10, d12, trivial⟩ ⟨u01, u03, u12, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut3 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (u01 : ¬ N.U 0 1) (u02 : ¬ N.U 0 2) (u13 : ¬ N.U 1 3) (u23 : ¬ N.U 2 3) :
    DSep N.g {N.r 0} {N.r 1} {N.r 2,N.r 3} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2,3} ∅ ∅ {0,1,2,3} {1,2} [(0,1),(0,2),(1,0),(1,3)] [(0,1),(0,2),(1,3),(2,3)]
      ⟨d01, d02, d10, d13, trivial⟩ ⟨u01, u02, u13, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut4 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (u01 : ¬ N.U 0 1) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1} {1} [(1,0),(2,0),(2,1),(3,0),(3,1)] [(0,1)]
      ⟨d10, d20, d21, d30, d31, trivial⟩ ⟨u01, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut5 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (u01 : ¬ N.U 0 1) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,2,3} {1,2,3} [(1,0),(2,0),(3,0)] [(0,1),(0,2),(0,3)]
      ⟨d10, d20, d30, trivial⟩ ⟨u01, u02, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut6 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (u01 : ¬ N.U 0 1) (u02 : ¬ N.U 0 2) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,2} {1,2} [(1,0),(2,0),(3,0),(3,1),(3,2)] [(0,1),(0,2)]
      ⟨d10, d20, d30, d31, d32, trivial⟩ ⟨u01, u02, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut7 (d10 : ¬ N.D 1 0) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d30 : ¬ N.D 3 0) (u01 : ¬ N.U 0 1) (u03 : ¬ N.U 0 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,3} {1,3} [(1,0),(2,0),(2,1),(2,3),(3,0)] [(0,1),(0,3)]
      ⟨d10, d20, d21, d23, d30, trivial⟩ ⟨u01, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut8 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (u01 : ¬ N.U 0 1) (u12 : ¬ N.U 1 2) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,2} {1} [(1,0),(1,2),(2,1),(3,0),(3,1),(3,2)] [(0,1),(1,2)]
      ⟨d10, d12, d21, d30, d31, d32, trivial⟩ ⟨u01, u12, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut9 (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (u01 : ¬ N.U 0 1) (u13 : ¬ N.U 1 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,3} {1} [(1,0),(1,3),(2,0),(2,1),(2,3),(3,1)] [(0,1),(1,3)]
      ⟨d10, d13, d20, d21, d23, d31, trivial⟩ ⟨u01, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut10 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (u01 : ¬ N.U 0 1) (u12 : ¬ N.U 1 2) (u13 : ¬ N.U 1 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,2,3} {1} [(1,0),(1,2),(1,3),(2,1),(3,1)] [(0,1),(1,2),(1,3)]
      ⟨d10, d12, d13, d21, d31, trivial⟩ ⟨u01, u12, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut11 (d10 : ¬ N.D 1 0) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d23 : ¬ N.D 2 3) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (u01 : ¬ N.U 0 1) (u02 : ¬ N.U 0 2) (u13 : ¬ N.U 1 3) (u23 : ¬ N.U 2 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 ∅ ∅ {0} {0,1,2,3} {1,2} [(1,0),(1,3),(2,0),(2,3),(3,1),(3,2)] [(0,1),(0,2),(1,3),(2,3)]
      ⟨d10, d13, d20, d23, d31, d32, trivial⟩ ⟨u01, u02, u13, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut12 (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (u03 : ¬ N.U 0 3) (u23 : ¬ N.U 2 3) :
    DSep N.g {N.r 0} {N.r 3} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 3 {2} ∅ ∅ {0,2,3} {3} [(0,3),(1,0),(1,2),(1,3),(3,0),(3,2)] [(0,3),(2,3)]
      ⟨d03, d10, d12, d13, d30, d32, trivial⟩ ⟨u03, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut13 (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) :
    DSep N.g {N.r 0} {N.r 3} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 3 {2} ∅ ∅ {0,2,3} {2,3} [(0,2),(0,3),(1,0),(1,2),(1,3),(3,0)] [(0,2),(0,3)]
      ⟨d02, d03, d10, d12, d13, d30, trivial⟩ ⟨u02, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut14 (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (u03 : ¬ N.U 0 3) (u13 : ¬ N.U 1 3) (u23 : ¬ N.U 2 3) :
    DSep N.g {N.r 3} {N.r 1} {N.r 2,N.r 0} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 3 1 {2,0} ∅ ∅ {0,1,2,3} {0,1,2} [(1,3),(3,0),(3,1),(3,2)] [(0,3),(1,3),(2,3)]
      ⟨d13, d30, d31, d32, trivial⟩ ⟨u03, u13, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut15 (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (d31 : ¬ N.D 3 1) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) (u12 : ¬ N.U 1 2) (u13 : ¬ N.U 1 3) :
    DSep N.g {N.r 3} {N.r 1} {N.r 2,N.r 0} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 3 1 {2,0} ∅ ∅ {0,1,2,3} {0,1} [(1,2),(1,3),(3,0),(3,1)] [(0,2),(0,3),(1,2),(1,3)]
      ⟨d12, d13, d30, d31, trivial⟩ ⟨u02, u03, u12, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut16 (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) :
    DSep N.g {N.r 0} {N.r 2} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 2 ∅ ∅ ∅ {0,2,3} {2,3} [(0,2),(0,3),(1,0),(1,2),(1,3),(2,0),(3,0)] [(0,2),(0,3)]
      ⟨d02, d03, d10, d12, d13, d20, d30, trivial⟩ ⟨u02, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut17 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) (u12 : ¬ N.U 1 2) :
    DSep N.g {N.r 2} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 2 1 ∅ ∅ ∅ {1,2} {1} [(0,1),(0,2),(1,2),(2,1),(3,1),(3,2)] [(1,2)]
      ⟨d01, d02, d12, d21, d31, d32, trivial⟩ ⟨u12, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut18 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d21 : ¬ N.D 2 1) (d31 : ¬ N.D 3 1) (u12 : ¬ N.U 1 2) (u13 : ¬ N.U 1 3) :
    DSep N.g {N.r 2} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 2 1 ∅ ∅ ∅ {1,2,3} {1} [(0,1),(0,2),(0,3),(1,2),(1,3),(2,1),(3,1)] [(1,2),(1,3)]
      ⟨d01, d02, d03, d12, d13, d21, d31, trivial⟩ ⟨u12, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut19 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d32 : ¬ N.D 3 2) (u12 : ¬ N.U 1 2) (u23 : ¬ N.U 2 3) :
    DSep N.g {N.r 2} {N.r 1} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 2 1 ∅ ∅ ∅ {1,2,3} {1,3} [(0,1),(0,2),(0,3),(1,2),(2,1),(2,3),(3,2)] [(1,2),(2,3)]
      ⟨d01, d02, d03, d12, d21, d23, d32, trivial⟩ ⟨u12, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut20 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d03 : ¬ N.D 0 3) :
    N.r 0 ∉ ancestors N.g {N.r 1} :=
  N.fromAnc 0 1 {1,2,3} [(0,1),(0,2),(0,3)] ⟨d01, d02, d03, trivial⟩ (by decide) (by decide +kernel)

theorem cut21 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) (d31 : ¬ N.D 3 1) (d32 : ¬ N.D 3 2) :
    N.r 0 ∉ ancestors N.g {N.r 1} :=
  N.fromAnc 0 1 {1,2} [(0,1),(0,2),(3,1),(3,2)] ⟨d01, d02, d31, d32, trivial⟩ (by decide) (by decide +kernel)

theorem cut22 (d01 : ¬ N.D 0 1) (d03 : ¬ N.D 0 3) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) :
    N.r 0 ∉ ancestors N.g {N.r 1} :=
  N.fromAnc 0 1 {1,3} [(0,1),(0,3),(2,1),(2,3)] ⟨d01, d03, d21, d23, trivial⟩ (by decide) (by decide +kernel)

theorem cut23 (d02 : ¬ N.D 0 2) (d12 : ¬ N.D 1 2) (d32 : ¬ N.D 3 2) :
    N.r 0 ∉ ancestors N.g {N.r 2} :=
  N.fromAnc 0 2 {2} [(0,2),(1,2),(3,2)] ⟨d02, d12, d32, trivial⟩ (by decide) (by decide +kernel)

theorem cut24 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 3} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 3 {2} ∅ {0} {0,2,3} {2,3} [(1,0),(1,2),(1,3),(3,0)] [(0,2),(0,3)]
      ⟨d10, d12, d13, d30, trivial⟩ ⟨u02, u03, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut25 (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (u03 : ¬ N.U 0 3) (u23 : ¬ N.U 2 3) :
    DSep (under N.g {N.r 0}) {N.r 0} {N.r 3} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 3 {2} ∅ {0} {0,2,3} {3} [(1,0),(1,2),(1,3),(3,0),(3,2)] [(0,3),(2,3)]
      ⟨d10, d12, d13, d30, d32, trivial⟩ ⟨u03, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut26 (d13 : ¬ N.D 1 3) (u03 : ¬ N.U 0 3) (u13 : ¬ N.U 1 3) (u23 : ¬ N.U 2 3) :
    DSep (under N.g {N.r 3}) {N.r 3} {N.r 1} {N.r 2,N.r 0} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 3 1 {2,0} ∅ {3} {0,1,2,3} {0,1,2} [(1,3)] [(0,3),(1,3),(2,3)]
      ⟨d13, trivial⟩ ⟨u03, u13, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut27 (d12 : ¬ N.D 1 2) (d13 : ¬ N.D 1 3) (u02 : ¬ N.U 0 2) (u03 : ¬ N.U 0 3) (u12 : ¬ N.U 1 2) (u13 : ¬ N.U 1 3) :
    DSep (under N.g {N.r 3}) {N.r 3} {N.r 1} {N.r 2,N.r 0} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 3 1 {2,0} ∅ {3} {0,1,2,3} {0,1} [(1,2),(1,3)] [(0,2),(0,3),(1,2),(1,3)]
      ⟨d12, d13, trivial⟩ ⟨u02, u03, u12, u13, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut28 (d01 : ¬ N.D 0 1) (d02 : ¬ N.D 0 2) :
    DSep (bar N.g {N.r 3,N.r 0}) {N.r 0} {N.r 1} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2} {3,0} ∅ {0,1,2,3} {1,2,3} [(0,1),(0,2)] []
      ⟨d01, d02, trivial⟩ trivial (by decide) (by decide +kernel) (by decide +kernel)

theorem cut29 (d01 : ¬ N.D 0 1) (d12 : ¬ N.D 1 2) (d32 : ¬ N.D 3 2) (u12 : ¬ N.U 1 2) :
    DSep (bar N.g {N.r 3,N.r 0}) {N.r 0} {N.r 1} {N.r 2} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 1 {2} {3,0} ∅ {0,1,2,3} {1,3} [(0,1),(1,2),(3,2)] [(1,2)]
      ⟨d01, d12, d32, trivial⟩ ⟨u12, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut30 (d02 : ¬ N.D 0 2) (d10 : ¬ N.D 1 0) (d12 : ¬ N.D 1 2) (d20 : ¬ N.D 2 0) (d30 : ¬ N.D 3 0) (d32 : ¬ N.D 3 2) (u02 : ¬ N.U 0 2) :
    DSep N.g {N.r 0} {N.r 2} ∅ := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 0 2 ∅ ∅ ∅ {0,2} {2} [(0,2),(1,0),(1,2),(2,0),(3,0),(3,2)] [(0,2)]
      ⟨d02, d10, d12, d20, d30, d32, trivial⟩ ⟨u02, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cut31 (d12 : ¬ N.D 1 2) (d21 : ¬ N.D 2 1) (d23 : ¬ N.D 2 3) (d32 : ¬ N.D 3 2) (u12 : ¬ N.U 1 2) (u23 : ¬ N.U 2 3) :
    DSep (bar N.g {N.r 0}) {N.r 2} {N.r 1} {N.r 0} := by
  simpa only [cutGraph, image_empty, image_insert, image_singleton, bar_empty, under_empty, insert_empty_eq] using
    N.fromCut 2 1 {0} {0} ∅ {0,1,2,3} {0,1,3} [(1,2),(2,1),(2,3),(3,2)] [(1,2),(2,3)]
      ⟨d12, d21, d23, d32, trivial⟩ ⟨u12, u23, trivial⟩ (by decide) (by decide +kernel) (by decide +kernel)

theorem cycle02 (d02 : N.D 0 2) (d20 : N.D 2 0) : False :=
  (lt_irrefl _) (lt_trans (N.before d02) (N.before d20))

theorem cycle03 (d03 : N.D 0 3) (d30 : N.D 3 0) : False :=
  (lt_irrefl _) (lt_trans (N.before d03) (N.before d30))

theorem cycle12 (d12 : N.D 1 2) (d21 : N.D 2 1) : False :=
  (lt_irrefl _) (lt_trans (N.before d12) (N.before d21))

theorem cycle13 (d13 : N.D 1 3) (d31 : N.D 3 1) : False :=
  (lt_irrefl _) (lt_trans (N.before d13) (N.before d31))

end Net
end

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

-- Each plan gives the incoming signals of T, Y, A and B in order.
-- A left input reads a role. A right input reads a fair random bit.
-- The probability of true is (2 + number of true inputs) / 8.
abbrev Draw := Fin 3 → Bool
abbrev X := R → Bool
abbrev Wire := R ⊕ Fin 3
abbrev Plan := R → List Wire

def four {α : Type} (a b c d : α) (i : R) : α :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d
def three {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i = 0 then a else if i = 1 then b else c

def signal (x : X) (d : Draw) : Wire → Bool := Sum.elim x d

def countOn (l : List Wire) (f : Wire → Bool) : ℕ :=
  (l.filter f).length

def table (p : Plan) (i : R) (f : Wire → Bool) (b : Bool) : ℚ :=
  let k := countOn (p i) f
  if b then (2 + k : ℚ) / 8 else (6 - k : ℚ) / 8

def weight (p : Plan) (inter : Bool) (x : X) (d : Draw) : ℚ :=
  let v := fun i => table p i (signal x d) (x i)
  (if inter then 1 else v 0) * v 1 * v 2 * v 3

def cells (p : Plan) (inter : Bool) (t y a b : Bool) : ℚ :=
  let w := fun d e f => weight p inter (four t y a b) (three d e f)
  (w true true true + w true true false + (w true false true + w true false false) +
   (w false true true + w false true false + (w false false true + w false false false))) / 8

abbrev Cells (K : Type) := Bool → Bool → Bool → Bool → K
def bs {K : Type} [Add K] (f : Bool → K) := f true + f false

def valF {K : Type} [Field K] (p : Cells K) : K :=
  let tab := fun t a b => bs fun y => p t y a b
  let ta := fun t a => bs fun b => tab t a b
  let tb := fun t b => bs fun a => tab t a b
  bs fun b => bs fun a =>
    (tab true a b / tb true b) * ((tb true b / bs (tb true)) *
      bs fun t => (ta t a / bs (fun s => ta s a)) * (p t true a b / tab t a b))
def valI {K : Type} [Field K] (q : Cells K) : K :=
  bs fun b => bs fun a => q true true a b

def Fail (p : Plan) := valF (cells p false) ≠ valI (cells p true)
instance (p : Plan) : Decidable (Fail p) := by unfold Fail; infer_instance

theorem table_norm (p : Plan) (i : R) (f : Wire → Bool) :
    ∑ b, table p i f b = 1 := by
  rw [Fintype.sum_bool]
  simp only [table, Bool.false_eq_true, ↓reduceIte]
  ring

def Small (p : Plan) := ∀ i, (p i).length ≤ 3
instance (p : Plan) : Decidable (Small p) := by unfold Small; infer_instance

theorem table_pos {p : Plan} (h : Small p) (i : R) (f : Wire → Bool) (b : Bool) :
    0 < table p i f b := by
  have h1 : countOn (p i) f ≤ 3 := le_trans (List.length_filter_le _ _) (h i)
  have h2 : (countOn (p i) f : ℚ) ≤ 3 := by exact_mod_cast h1
  have h3 : 0 ≤ (countOn (p i) f : ℚ) := Nat.cast_nonneg _
  cases b <;> simp [table] <;> linarith

theorem cells_pos {p : Plan} (h : Small p) (t y a b : Bool) :
    0 < cells p false t y a b := by
  have hw (d : Draw) : 0 < weight p false (four t y a b) d :=
    mul_pos (mul_pos (mul_pos (table_pos h _ _ _) (table_pos h _ _ _))
      (table_pos h _ _ _)) (table_pos h _ _ _)
  exact div_pos (add_pos (add_pos (add_pos (hw _) (hw _)) (add_pos (hw _) (hw _)))
    (add_pos (add_pos (hw _) (hw _)) (add_pos (hw _) (hw _)))) (by norm_num : (0:ℚ) < 8)

theorem four_ext (x : X) : four (x 0) (x 1) (x 2) (x 3) = x := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases h with rfl|rfl|rfl|rfl <;> rfl

theorem draw_sum {K : Type} [AddCommMonoid K] (f : Draw → K) :
    ∑ d, f d = bs fun a => bs fun b => bs fun c => f (three a b c) := by
  let e : Draw ≃ Bool × Bool × Bool :=
    { toFun := fun d => (d 0,d 1,d 2)
      invFun := fun p => three p.1 p.2.1 p.2.2
      left_inv := by
        intro d; funext i
        have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases h with rfl|rfl|rfl <;> rfl
      right_inv := fun _ => rfl }
  rw [← e.symm.sum_comp f]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, bs]
  rfl

set_option maxHeartbeats 5000000
-- Exact rational evaluations at T = Y = true. Each diff lemma supplies
-- the numerical inequality for the corresponding bad lemma below.
theorem diff0 : Fail (four [] [.inl 0] [] []) := by decide +kernel
theorem diff1 : Fail (four [] [] [.inl 0, .inl 1] []) := by decide +kernel
theorem diff2 : Fail (four [] [.inr 0] [.inl 0, .inr 0] []) := by decide +kernel
theorem diff3 : Fail (four [.inl 2] [.inl 2] [] []) := by decide +kernel
theorem diff4 : Fail (four [.inl 2] [] [.inl 1] []) := by decide +kernel
theorem diff5 : Fail (four [.inl 2] [.inr 0] [.inr 0] []) := by decide +kernel
theorem diff6 : Fail (four [.inr 0] [.inl 2] [.inr 0] []) := by decide +kernel
theorem diff7 : Fail (four [.inr 0] [] [.inl 1, .inr 0] []) := by decide +kernel
theorem diff8 : Fail (four [.inr 0] [.inr 1] [.inr 0, .inr 1] []) := by decide +kernel
theorem diff9 : Fail (four [] [] [.inl 0, .inr 0] [.inl 1, .inr 0]) := by decide +kernel
theorem diff10 : Fail (four [] [.inr 0] [.inl 0, .inr 1] [.inr 0, .inr 1]) := by decide +kernel
theorem diff11 : Fail (four [.inl 2] [.inl 3] [] [.inl 2]) := by decide +kernel
theorem diff12 : Fail (four [.inl 2] [.inl 3] [.inl 3] []) := by decide +kernel
theorem diff13 : Fail (four [.inl 2] [] [.inl 3] [.inl 1]) := by decide +kernel
theorem diff14 : Fail (four [.inl 2] [.inr 0] [.inl 3] [.inr 0]) := by decide +kernel
theorem diff15 : Fail (four [.inl 2] [.inl 3] [.inr 0] [.inr 0]) := by decide +kernel
theorem diff16 : Fail (four [.inr 0] [.inl 3] [.inr 0] [.inl 2]) := by decide +kernel
theorem diff17 : Fail (four [.inr 0] [] [.inr 0, .inr 1] [.inl 1, .inr 1]) := by decide +kernel
theorem diff18 : Fail (four [.inr 0] [.inr 1] [.inr 0, .inr 2] [.inr 1, .inr 2]) := by decide +kernel
theorem diff19 : Fail (four [.inl 1] [.inl 2] [] []) := by decide +kernel
theorem diff20 : Fail (four [.inl 1] [] [.inl 1] []) := by decide +kernel
theorem diff21 : Fail (four [.inl 1] [.inr 0] [.inr 0] []) := by decide +kernel
theorem diff22 : Fail (four [.inr 0] [.inr 0] [.inl 1] []) := by decide +kernel
theorem diff23 : Fail (four [] [] [] [.inl 0, .inl 1]) := by decide +kernel
theorem diff24 : Fail (four [] [.inr 0] [] [.inl 0, .inr 0]) := by decide +kernel
theorem diff25 : Fail (four [.inl 3] [.inl 3] [] []) := by decide +kernel
theorem diff26 : Fail (four [.inl 3] [] [] [.inl 1]) := by decide +kernel
theorem diff27 : Fail (four [.inl 3] [.inr 0] [] [.inr 0]) := by decide +kernel
theorem diff28 : Fail (four [.inr 0] [.inl 3] [] [.inr 0]) := by decide +kernel
theorem diff29 : Fail (four [.inr 0] [] [] [.inl 1, .inr 0]) := by decide +kernel
theorem diff30 : Fail (four [.inr 0] [.inr 1] [] [.inr 0, .inr 1]) := by decide +kernel
theorem diff31 : Fail (four [] [] [.inl 1, .inr 0] [.inl 0, .inr 0]) := by decide +kernel
theorem diff32 : Fail (four [] [.inr 0] [.inr 0, .inr 1] [.inl 0, .inr 1]) := by decide +kernel
theorem diff33 : Fail (four [.inl 3] [.inl 2] [.inl 3] []) := by decide +kernel
theorem diff34 : Fail (four [.inl 3] [.inl 2] [] [.inl 2]) := by decide +kernel
theorem diff35 : Fail (four [.inl 3] [] [.inl 1] [.inl 2]) := by decide +kernel
theorem diff36 : Fail (four [.inl 3] [.inr 0] [.inr 0] [.inl 2]) := by decide +kernel
theorem diff37 : Fail (four [.inl 3] [.inl 2] [.inr 0] [.inr 0]) := by decide +kernel
theorem diff38 : Fail (four [.inr 0] [.inl 2] [.inl 3] [.inr 0]) := by decide +kernel
theorem diff39 : Fail (four [.inr 0] [] [.inl 1, .inr 1] [.inr 0, .inr 1]) := by decide +kernel
theorem diff40 : Fail (four [.inr 0] [.inr 1] [.inr 1, .inr 2] [.inr 0, .inr 2]) := by decide +kernel
theorem diff41 : Fail (four [.inl 1] [.inl 3] [] []) := by decide +kernel
theorem diff42 : Fail (four [.inl 1] [] [] [.inl 1]) := by decide +kernel
theorem diff43 : Fail (four [.inl 1] [.inr 0] [] [.inr 0]) := by decide +kernel
theorem diff44 : Fail (four [.inr 0] [.inr 0] [] [.inl 1]) := by decide +kernel
theorem diff45 : Fail (four [.inl 1] [] [.inl 0] []) := by decide +kernel
theorem diff46 : Fail (four [.inl 1] [] [.inl 3] [.inl 0]) := by decide +kernel
theorem diff47 : Fail (four [.inl 1, .inl 3] [] [] []) := by decide +kernel
theorem diff48 : Fail (four [.inl 1, .inr 0] [] [] [.inr 0]) := by decide +kernel
theorem diff49 : Fail (four [.inl 1, .inr 0] [] [.inl 3, .inr 0] []) := by decide +kernel
theorem diff50 : Fail (four [.inl 1, .inr 0] [] [.inr 0, .inr 1] [.inr 1]) := by decide +kernel
theorem diff51 : Fail (four [.inr 0] [.inr 0] [.inl 0] []) := by decide +kernel
theorem diff52 : Fail (four [.inr 0] [.inr 0] [.inl 3] [.inl 0]) := by decide +kernel
theorem diff53 : Fail (four [.inl 3, .inr 0] [.inr 0] [] []) := by decide +kernel
theorem diff54 : Fail (four [.inr 0, .inr 1] [.inr 0] [] [.inr 1]) := by decide +kernel
theorem diff55 : Fail (four [.inr 0, .inr 1] [.inr 0] [.inl 3, .inr 1] []) := by decide +kernel
theorem diff56 : Fail (four [.inr 0, .inr 1] [.inr 0] [.inr 1, .inr 2] [.inr 2]) := by decide +kernel

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open scoped Classical
namespace Net
variable {n : ℕ} (N : Net n)

abbrev Bus := Wire → Bool

def card (v : Fin n) := if N.Hidden v then Fintype.card Bus else 2
abbrev V (v : Fin n) := Fin (N.card v)
abbrev Full := ∀ v, N.V v

theorem vis (i : R) : ¬ N.Hidden (N.r i) := fun h => h ⟨_,rfl⟩

def obs (i : R) : N.V (N.r i) ≃ Bool :=
  Fintype.equivOfCardEq (by simp [V,card,N.vis])
def hid (v : Fin n) (h : N.Hidden v) : N.V v ≃ Bus :=
  Fintype.equivOfCardEq (by simp [V,card,h])

def project (z : N.Full) : X := fun i => N.obs i (z (N.r i))

def assemble {P : Fin n → Type} (f : ∀ i, P (N.r i))
    (g : ∀ v, N.Hidden v → P v) (v : Fin n) : P v :=
  if h : ∃ i, N.r i = v then h.choose_spec ▸ f h.choose else g v h

theorem atObs {P : Fin n → Type} (f : ∀ i, P (N.r i))
    (g : ∀ v, N.Hidden v → P v) (i : R) :
    N.assemble f g (N.r i) = f i := by
  unfold assemble
  rw [dite_eq_left (show ∃ k, N.r k = N.r i from ⟨_,rfl⟩)]
  generalize_proofs h
  have e := h.choose_spec
  have t := N.inj e
  generalize h.choose = j at *
  subst j; rfl

theorem atHid {P : Fin n → Type} (f : ∀ i, P (N.r i))
    (g : ∀ v, N.Hidden v → P v) {v : Fin n} (h : N.Hidden v) :
    N.assemble f g v = g v h := dite_eq_right h

-- Each hidden vertex has a coordinate for every signal.  A coordinate can
-- be read from any parent witnessing the final edge of a transmission.
def src (s : Fin 3 → Fin n) : Wire → Fin n := Sum.elim N.r s

def readBit (s : Fin 3 → Fin n) (v : Fin n) (z : N.Full) (w : Wire) : Bool :=
  if h : N.Feed (N.src s w) v then
    let u := (N.last h).choose
    if a : N.Hidden u then N.hid u a (z u) w
    else N.project z (Classical.choose (not_not.mp a))
  else false

def relay (s : Fin 3 → Fin n) (v : Fin n) (z : N.Full) (d : Draw) (w : Wire) : Bool :=
  if v = N.src s w then Sum.elim (fun _ => false) d w else N.readBit s v z w

def factor (s : Fin 3 → Fin n) (p : Plan) (v : Fin n) (z : N.Full)
    (d : Draw) : N.V v → ℝ :=
  N.assemble (P := fun u => N.V u → ℝ)
    (fun i b => (table p i (N.readBit s (N.r i) z) (N.obs i b) : ℝ))
    (fun u h b => if N.hid u h b = N.relay s u z d then 1 else 0) v

variable (s : Fin 3 → Fin n) (p : Plan)

theorem read_local (v : Fin n) (z z' : N.Full) (e : ∀ u ∈ N.g v, z u = z' u) :
    N.readBit s v z = N.readBit s v z' := by
  funext w
  unfold readBit
  split
  next h =>
    dsimp only
    have E := e _ (N.last h).choose_spec.1
    split
    · rw [E]
    next a =>
      have t := (not_not.mp a).choose_spec
      unfold project
      rw [e _ (t.symm ▸ (N.last h).choose_spec.1)]
  · rfl

theorem fac_local (v : Fin n) (z z' : N.Full) (e : ∀ u ∈ N.g v, z u = z' u) (d : Draw) :
    N.factor s p v z d = N.factor s p v z' d := by
  by_cases h : N.Hidden v
  · have H : N.relay s v z d = N.relay s v z' d := by
      funext w; unfold relay; rw [N.read_local s v z z' e]
    rw [factor, factor, N.atHid _ _ h,N.atHid _ _ h,H]
  · obtain ⟨i,rfl⟩ := not_not.mp h
    rw [factor, factor, N.atObs, N.atObs, N.read_local s _ _ _ e]

theorem fac_norm (v : Fin n) (z : N.Full) (d : Draw) :
    ∑ b, N.factor s p v z d b = 1 := by
  by_cases h : N.Hidden v
  · rw [factor,N.atHid _ _ h]
    simp only [← Equiv.eq_symm_apply, sum_ite_eq', mem_univ, ite_true]
  · obtain ⟨i,rfl⟩ := not_not.mp h
    rw [factor,N.atObs]
    rw [Equiv.sum_comp (N.obs i) (fun b => (table p i (N.readBit s (N.r i) z) b : ℝ))]
    rw [← Rat.cast_sum, table_norm, Rat.cast_one]

theorem fac_nonneg (hp : Small p) (v : Fin n) (z : N.Full) (d : Draw) (b : N.V v) :
    0 ≤ N.factor s p v z d b := by
  by_cases h : N.Hidden v
  · rw [factor,N.atHid _ _ h]; split <;> norm_num
  · obtain ⟨i,rfl⟩ := not_not.mp h
    rw [factor,N.atObs]
    exact Rat.cast_nonneg.mpr (table_pos hp _ _ _).le

end Net
end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
open scoped Classical
namespace Net
variable {n : ℕ} (N : Net n) (s : Fin 3 → Fin n)
abbrev Toss (n : ℕ) := Fin n → Draw

def pick (s : Fin 3 → Fin n) (d : Toss n) : Draw := fun k => d (s k) k

def content (x : X) (d : Toss n) (v : Fin n) (w : Wire) : Bool :=
  if v = N.src s w ∨ N.Feed (N.src s w) v then signal x (pick s d) w else false

-- For fixed draws and role values, this is the unique assignment
-- consistent with all deterministic transmissions.
def fill (x : X) (d : Toss n) : N.Full :=
  N.assemble (P := N.V) (fun i => (N.obs i).symm (x i))
    (fun v h => (N.hid v h).symm (N.content s x d v))

theorem project_fill (x : X) (d : Toss n) : N.project (N.fill s x d) = x := by
  funext i
  unfold project fill
  rw [N.atObs,Equiv.apply_symm_apply]

def Ready (z : N.Full) (d : Toss n) (v : Fin n) :=
  ∀ h : N.Hidden v, N.hid v h (z v) = N.content s (N.project z) d v

theorem ready_fill (x : X) (d : Toss n) (v : Fin n) : N.Ready s (N.fill s x d) d v := by
  intro h
  rw [N.project_fill]
  unfold fill
  rw [N.atHid _ _ h,Equiv.apply_symm_apply]

variable (hs : ∀ k, (∃ v, N.Hidden v) → N.Hidden (s k))
include hs

theorem read_eq (z : N.Full) (d : Toss n) (v : Fin n)
    (hr : ∀ u ∈ N.g v, N.Ready s z d u) (w : Wire)
    (h : N.Feed (N.src s w) v) (hw : ∀ k, w = .inr k → ∃ u, N.Hidden u) :
    N.readBit s v z w = signal (N.project z) (pick s d) w := by
  unfold readBit
  rw [dite_eq_left h]
  dsimp only
  have H := (N.last h).choose_spec
  split
  next a =>
    rw [hr _ H.1 a,content, ite_eq_left (H.2.imp_right And.right)]
  next a =>
    have t := H.2.resolve_right (fun q => a q.1)
    have e := (not_not.mp a).choose_spec.trans t
    cases w with
    | inl i =>
      have eq := N.inj e
      exact congrArg (N.project z) eq
    | inr k => exact (hs k (hw k rfl) ⟨_, e⟩).elim

theorem relay_eq (z : N.Full) (d : Toss n) (v : Fin n) (h : N.Hidden v)
    (hr : ∀ u ∈ N.g v, N.Ready s z d u) :
    N.relay s v z (d v) = N.content s (N.project z) d v := by
  funext w
  unfold relay content
  by_cases e : v = N.src s w
  · rw [ite_eq_left e, ite_eq_left (Or.inl e)]
    cases w with
    | inl i => exact (h ⟨i,e.symm⟩).elim
    | inr k => rw [e]; rfl
  rw [ite_eq_right e]
  by_cases t : N.Feed (N.src s w) v
  · rw [ite_eq_left (Or.inr t), N.read_eq s hs z d v hr w t (fun _ _ => ⟨_,h⟩)]
  · rw [ite_eq_right (not_or.mpr ⟨e,t⟩), readBit,dite_eq_right t]

theorem unique_fill (z : N.Full) (d : Toss n)
    (h : ∀ v, ∀ hv : N.Hidden v, N.hid v hv (z v) = N.relay s v z (d v)) :
    z = N.fill s (N.project z) d := by
  have hr (v : Fin n) : N.Ready s z d v := by
    induction v using (measure N.rank).wf.induction with
    | h v ih =>
      intro hv
      rw [h v hv, N.relay_eq s hs z d v hv (fun u hu => ih u (N.lt _ _ hu))]
  funext v
  unfold fill
  by_cases hv : N.Hidden v
  · rw [N.atHid _ _ hv, Equiv.eq_symm_apply]
    exact hr v hv
  · obtain ⟨i,rfl⟩ := not_not.mp hv
    rw [N.atObs,Equiv.eq_symm_apply]; rfl

variable (p : Plan)

def Routes (p : Plan) := ∀ i, ∀ w ∈ p i, N.Feed (N.src s w) (N.r i) ∧ (∀ k, w = .inr k → ∃ u, N.Hidden u)

theorem role_factor (hp : N.Routes s p) (x : X) (d : Toss n) (i : R) :
    N.factor s p (N.r i) (N.fill s x d) (d (N.r i)) (N.fill s x d (N.r i)) =
      (table p i (signal x (pick s d)) (x i) : ℝ) := by
  rw [factor,N.atObs]
  have a : (p i).filter (N.readBit s (N.r i) (N.fill s x d)) =
      (p i).filter (signal x (pick s d)) := by
    apply List.filter_congr
    intro w hw
    have q := N.read_eq s hs (N.fill s x d) d (N.r i)
      (fun u _ => N.ready_fill s x d u) w (hp i w hw).1 (hp i w hw).2
    rw [N.project_fill] at q
    exact q
  have t : N.obs i (N.fill s x d (N.r i)) = x i := congrFun (N.project_fill s x d) i
  simp only [table, countOn, a, t]

def fixed (p : Plan) (inter : Bool) (z : N.Full) (d : Toss n) (v : Fin n) : ℝ :=
  if inter = true ∧ v = N.r 0 then 1 else N.factor s p v z (d v) (z v)

theorem prod_fill (hp : N.Routes s p) (inter : Bool) (x : X) (d : Toss n) :
    ∏ v, N.fixed s p inter (N.fill s x d) d v =
      (weight p inter x (pick s d) : ℝ) := by
  have hid1 (v : Fin n) (_ : v ∈ univ) (hv : v ∉ univ.image N.r) :
      N.fixed s p inter (N.fill s x d) d v = 1 := by
    have h : N.Hidden v := by simpa [Hidden] using hv
    have a := N.relay_eq s hs (N.fill s x d) d v h (fun u _ => N.ready_fill s x d u)
    unfold fixed
    split
    · rfl
    · rw [factor, N.atHid _ _ h, a, N.ready_fill s x d v h, ite_eq_left rfl]
  rw [← prod_subset (subset_univ _) hid1, prod_image N.inj.injOn, Fin.prod_univ_four]
  have f (i : R) :
      N.fixed s p inter (N.fill s x d) d (N.r i) =
      if inter = true ∧ i = 0 then 1 else (table p i (signal x (pick s d)) (x i) : ℝ) := by
    simp only [fixed,N.inj.eq_iff,N.role_factor s hs p hp x d i]
  cases inter <;> simp [f, weight]

theorem prod_other (inter : Bool) (z : N.Full) (d : Toss n)
    (hz : z ≠ N.fill s (N.project z) d) :
    ∏ v, N.fixed s p inter z d v = 0 := by
  by_contra h
  apply hz
  apply N.unique_fill s hs
  intro v hv
  by_contra q
  apply h
  apply prod_eq_zero (mem_univ v)
  rw [fixed,ite_eq_right (fun a => hv ⟨_,a.2.symm⟩),factor,N.atHid _ _ hv, ite_eq_right q]

end Net
end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

def avg {α : Type} [Fintype α] (f : α → ℝ) := (∑ i, f i) / Fintype.card α

theorem avg_const {α : Type} [Fintype α] [Nonempty α] (a : ℝ) :
    avg (fun _ : α => a) = a := by
  have h : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp [avg, mul_comm, h]

theorem avg_sum {α β : Type} [Fintype α] (S : Finset β) (f : β → α → ℝ) :
    ∑ i ∈ S, avg (f i) = avg fun d => ∑ i ∈ S, f i d := by
  unfold avg; rw [← sum_div,sum_comm]

namespace Net
variable {n : ℕ} (N : Net n) (s : Fin 3 → Fin n)

-- Exchange the selected coordinates with a fresh uniform draw.
-- This works even when several signals originate at the same vertex.
theorem avg_pick (f : Draw → ℝ) : avg (fun d : Toss n => f (pick s d)) = avg f := by
  let swap : Toss n × Draw → Toss n × Draw := fun z =>
    (fun i k => if i = s k then z.2 k else z.1 i k, pick s z.1)
  have inv : Function.Involutive swap := by
    rintro ⟨a,b⟩
    apply Prod.ext
    · funext i k; by_cases h : i = s k <;> simp [swap,pick,h]
    · funext k; simp [swap,pick]
  let e : Toss n × Draw ≃ Toss n × Draw := ⟨swap,swap,inv,inv⟩
  have h := e.sum_comp (fun z => f z.2)
  change ∑ z : Toss n × Draw, f (pick s z.1) = ∑ z : Toss n × Draw, f z.2 at h
  simp only [Fintype.sum_prod_type,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at h
  have h₁ : (Fintype.card (Toss n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have h₂ : (Fintype.card Draw : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  unfold avg
  rw [div_eq_div_iff h₁ h₂, mul_comm,mul_comm _ (Fintype.card (Toss n) : ℝ)]
  exact h

variable (p : Plan)
def raw (v : Fin n) (z : N.Full) (b : N.V v) : ℝ :=
  avg fun d => N.factor s p v z d b

theorem raw_norm (v : Fin n) (z : N.Full) : ∑ b, N.raw s p v z b = 1 := by
  unfold raw
  rw [avg_sum]
  simp only [N.fac_norm,avg_const]

theorem raw_nn (hp : Small p) (v : Fin n) (z : N.Full) (b : N.V v) :
    0 ≤ N.raw s p v z b :=
  div_nonneg (sum_nonneg fun _ _ => N.fac_nonneg s p hp _ _ _ _) (Nat.cast_nonneg _)

def trunc (K : ∀ v, N.Full → N.V v → ℝ) (inter : Bool) (z : N.Full) :=
  ∏ v ∈ univ \ (if inter then {N.r 0} else ∅), K v z (z v)

theorem trunc_avg (inter : Bool) (z : N.Full) :
    N.trunc (N.raw s p) inter z = avg fun d => ∏ v, N.fixed s p inter z d v := by
  let f := fun v (d : Draw) =>
    if inter = true ∧ v = N.r 0 then (1 : ℝ) else N.factor s p v z d (z v)
  have pr : N.trunc (N.raw s p) inter z = ∏ v, avg (f v) := by
    symm
    rw [← prod_subset (subset_univ (univ \ (if inter then {N.r 0} else ∅))) (by
      intro v hv ho
      have E : inter = true ∧ v = N.r 0 := by cases inter <;> simp_all
      simp only [f, ite_eq_left E, avg_const])]
    apply prod_congr rfl
    intro v hv
    have E : ¬(inter = true ∧ v = N.r 0) := by
      rintro ⟨a,e⟩; simp [a,e] at hv
    simp only [f,ite_eq_right E,raw]
  rw [pr]
  unfold avg
  rw [prod_div_distrib, Fintype.prod_sum f, prod_const,card_univ]
  simp only [Toss,Fintype.card_fun,Nat.cast_pow]
  rfl

def cell (P : N.Full → ℝ) (t y a b : Bool) : ℝ :=
  ∑ z ∈ univ.filter (fun z => N.project z = four t y a b), P z

theorem project_raw (hs : ∀ k, (∃ v, N.Hidden v) → N.Hidden (s k)) (hp : N.Routes s p)
    (inter : Bool) (t y a b : Bool) :
    N.cell (N.trunc (N.raw s p) inter) t y a b = (cells p inter t y a b : ℝ) := by
  let x := four t y a b
  unfold cell
  simp only [N.trunc_avg]
  rw [avg_sum]
  trans avg fun d : Toss n => (weight p inter x (pick s d) : ℝ)
  · apply congrArg avg
    funext d
    rw [sum_eq_single_of_mem (N.fill s x d)
      (mem_filter.mpr ⟨mem_univ _, N.project_fill s x d⟩)]
    · exact N.prod_fill s hs p hp inter x d
    · intro z hz ne
      apply N.prod_other s hs
      rw [(mem_filter.mp hz).2]
      exact ne
  rw [avg_pick s (fun d => (weight p inter x d : ℝ))]
  unfold avg
  rw [draw_sum]
  have c : Fintype.card Draw = 8 := by simp [Draw]
  rw [c]
  simp only [cells,bs,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat, Nat.cast_ofNat]
  rfl

end Net
end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace Net
variable {n : ℕ} (N : Net n) (P : N.Full → ℝ)

def put (z : N.Full) (i : R) (b : Bool) : N.Full :=
  Function.update z (N.r i) ((N.obs i).symm b)

theorem put_same (z : N.Full) (i : R) (b : Bool) : N.project (N.put z i b) i = b := by
  simp [project,put]
theorem put_other (z : N.Full) {i j : R} (h : i ≠ j) (b : Bool) :
    N.project (N.put z i b) j = N.project z j := by
  simp [project,put,Function.update_of_ne (N.inj.ne h.symm)]

theorem bitSum (z : N.Full) (i : R) (f : N.Full → ℝ) :
    ∑ u, f (Function.update z (N.r i) u) = bs fun b => f (N.put z i b) := by
  rw [← (N.obs i).symm.sum_comp (fun u => f (Function.update z (N.r i) u)), Fintype.sum_bool]
  rfl

theorem margBit (z : N.Full) (i : R) (S : Finset (Fin n)) (h : N.r i ∉ S) :
    marg P S z = bs fun b => marg P (insert (N.r i) S) (N.put z i b) := by
  rw [← sum_marg_insert P h z]
  exact N.bitSum z i _

theorem offBit (z : N.Full) (i : R) (S : Finset (Fin n)) (h : N.r i ∉ S)
    (f : N.Full → ℝ) :
    ∑ x ∈ off (insert (N.r i) S) z, f x =
      ∑ x ∈ off S z, bs fun b => f (N.put x i b) := by
  rw [sum_off_insert h]
  exact sum_congr rfl (fun _ _ => N.bitSum _ i f)

theorem allCell (z : N.Full) :
    marg P {N.r 1,N.r 0,N.r 2,N.r 3} z =
      N.cell P (N.project z 0) (N.project z 1) (N.project z 2) (N.project z 3) := by
  unfold marg cell
  rw [four_ext]
  congr 1
  ext w
  simp only [mem_filter,mem_univ,true_and]
  simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  constructor
  · rintro ⟨h1,h0,h2,h3⟩
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl|rfl|rfl|rfl <;> simp only [project,h0,h1,h2,h3]
  · intro h
    have e (i : R) := (N.obs i).injective (congrFun h i)
    exact ⟨e 1,e 0,e 2,e 3⟩

theorem m023 (z : N.Full) :
    marg P {N.r 0,N.r 2,N.r 3} z =
      bs fun x1 => N.cell P (N.project z 0) x1 (N.project z 2) (N.project z 3) := by
  rw [N.margBit P z 1 _ (by simp [N.inj.eq_iff])]
  simp only [N.allCell, N.put_same, N.put_other _ (show (1 : R) ≠ 0 by decide), N.put_other _ (show (1 : R) ≠ 2 by decide), N.put_other _ (show (1 : R) ≠ 3 by decide)]

theorem m02 (z : N.Full) :
    marg P {N.r 0,N.r 2} z =
      bs fun x3 => bs fun x1 => N.cell P (N.project z 0) x1 (N.project z 2) x3 := by
  rw [N.margBit P z 3 _ (by simp [N.inj.eq_iff])]
  have e : {N.r 3,N.r 0,N.r 2} = ({N.r 0,N.r 2,N.r 3} : Finset _) := by ext; simp only [mem_insert,mem_singleton]; tauto
  rw [e]
  simp only [N.m023, N.put_same, N.put_other _ (show (3 : R) ≠ 0 by decide), N.put_other _ (show (3 : R) ≠ 2 by decide)]

theorem m03 (z : N.Full) :
    marg P {N.r 0,N.r 3} z =
      bs fun x2 => bs fun x1 => N.cell P (N.project z 0) x1 x2 (N.project z 3) := by
  rw [N.margBit P z 2 _ (by simp [N.inj.eq_iff])]
  have e : {N.r 2,N.r 0,N.r 3} = ({N.r 0,N.r 2,N.r 3} : Finset _) := by ext; simp only [mem_insert,mem_singleton]; tauto
  rw [e]
  simp only [N.m023, N.put_same, N.put_other _ (show (2 : R) ≠ 0 by decide), N.put_other _ (show (2 : R) ≠ 3 by decide)]

theorem m0 (z : N.Full) :
    marg P {N.r 0} z =
      bs fun x3 => bs fun x2 => bs fun x1 => N.cell P (N.project z 0) x1 x2 x3 := by
  rw [N.margBit P z 3 _ (by simp [N.inj.eq_iff])]
  have e : {N.r 3,N.r 0} = ({N.r 0,N.r 3} : Finset _) := by ext; simp only [mem_insert,mem_singleton]; tauto
  rw [e]
  simp only [N.m03, N.put_same, N.put_other _ (show (3 : R) ≠ 0 by decide)]

theorem m2 (z : N.Full) :
    marg P {N.r 2} z =
      bs fun x0 => bs fun x3 => bs fun x1 => N.cell P x0 x1 (N.project z 2) x3 := by
  rw [N.margBit P z 0 _ (by simp [N.inj.eq_iff])]
  simp only [N.m02, N.put_same, N.put_other _ (show (0 : R) ≠ 2 by decide)]

theorem m01 (z : N.Full) :
    marg P {N.r 0,N.r 1} z =
      bs fun b => bs fun a => N.cell P (N.project z 0) (N.project z 1) a b := by
  rw [N.margBit P z 3 _ (by simp [N.inj.eq_iff])]
  have step (w : N.Full) :
      marg P {N.r 3,N.r 0,N.r 1} w =
        bs fun a => N.cell P (N.project w 0) (N.project w 1) a (N.project w 3) := by
    rw [N.margBit P w 2 _ (by simp [N.inj.eq_iff])]
    have e : {N.r 2,N.r 3,N.r 0,N.r 1} = ({N.r 1,N.r 0,N.r 2,N.r 3} : Finset _) := by
      ext; simp only [mem_insert,mem_singleton]; tauto
    rw [e]
    simp only [N.allCell, N.put_same,N.put_other _ (show (2 : R) ≠ 0 by decide),
      N.put_other _ (show (2 : R) ≠ 1 by decide),N.put_other _ (show (2 : R) ≠ 3 by decide)]
  simp only [step,N.put_same,N.put_other _ (show (3 : R) ≠ 0 by decide),
    N.put_other _ (show (3 : R) ≠ 1 by decide)]

theorem offOne (z : N.Full) (i : R) (f : N.Full → ℝ) :
    ∑ x ∈ off {N.r i} z, f x = bs fun b => f (N.put z i b) := by
  simpa only [insert_empty_eq,off_empty,sum_singleton] using
    N.offBit z i ∅ (notMem_empty _) f

-- Reduce the mapped formula to the four binary roles. Every rebinding
-- still fixes all coordinates outside its specified summation set.
theorem evalF (z : N.Full) (ht : N.project z 0 = true) (hy : N.project z 1 = true) :
    (F.map N.r).eval P z = valF (N.cell P) := by
  have e : {N.r 2,N.r 0,N.r 3} = ({N.r 0,N.r 2,N.r 3} : Finset _) := by
    ext; simp only [mem_insert,mem_singleton]; tauto
  have e' : {N.r 3,N.r 0} = ({N.r 0,N.r 3} : Finset _) := by
    ext; simp only [mem_insert,mem_singleton]; tauto
  have esum (S : Finset (Fin n)) (x : N.Full) (f : Formula (Fin n)) :
      (Formula.sum S f).eval P x = ∑ w ∈ off S x, f.eval P w := rfl
  simp only [F, Formula.map, image_insert, image_singleton, esum, Formula.eval_mul,
    Formula.eval_prob, N.offBit _ 2 _ (show N.r 2 ∉ ({N.r 3} : Finset _) by simp [N.inj.eq_iff]),
    N.offOne, cond, singleton_union, e, e', N.allCell, N.m023, N.m02, N.m03, N.m0, N.m2,
    N.put_same, N.put_other _ (show (0 : R) ≠ 1 by decide),
    N.put_other _ (show (0 : R) ≠ 2 by decide), N.put_other _ (show (0 : R) ≠ 3 by decide),
    N.put_other _ (show (2 : R) ≠ 0 by decide), N.put_other _ (show (2 : R) ≠ 1 by decide),
    N.put_other _ (show (2 : R) ≠ 3 by decide), N.put_other _ (show (3 : R) ≠ 0 by decide),
    N.put_other _ (show (3 : R) ≠ 1 by decide), ht, hy, valF]

theorem evalI (z : N.Full) (ht : N.project z 0 = true) (hy : N.project z 1 = true)
    (M : Model N.g N.V) :
    M.effect (N.r 0) (N.r 1) z = valI (N.cell (N.trunc M.cpt true)) := by
  have e : M.effect (N.r 0) (N.r 1) z = marg (N.trunc M.cpt true) {N.r 0,N.r 1} z := by
    unfold Model.effect marg Model.doJoint trunc
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,ite_true,sum_filter]
    apply sum_congr rfl
    intro w _
    by_cases h : w (N.r 0) = z (N.r 0) <;> simp [h]
  rw [e,N.m01,ht,hy]; rfl

end Net
end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

-- Right limits at zero. We only need finite sums, finite products and
-- quotients with a strictly positive limiting denominator.
def Lim (f : ℝ → ℝ) (x : ℝ) :=
  ∀ a : ℝ, 0 < a → ∃ b : ℝ, 0 < b ∧ ∀ e : ℝ, 0 < e → e < b → |f e - x| < a

theorem limConst (x : ℝ) : Lim (fun _ => x) x :=
  fun _ ha => ⟨1, zero_lt_one, fun _ _ _ => by simpa⟩

theorem limAdd {f g : ℝ → ℝ} {x y : ℝ} (h : Lim f x) (k : Lim g y) :
    Lim (fun e => f e + g e) (x + y) := by
  intro a ha
  obtain ⟨b,hb,hf⟩ := h _ (half_pos ha)
  obtain ⟨c,hc,hg⟩ := k _ (half_pos ha)
  refine ⟨_,lt_min hb hc,fun e he t => ?_⟩
  rw [show f e + g e - (x+y) = f e - x + (g e - y) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [lt_min_iff] at t
  exact (add_lt_add (hf e he t.1) (hg e he t.2)).trans_eq (add_halves a)

theorem limMul {f g : ℝ → ℝ} {x y : ℝ} (h : Lim f x) (k : Lim g y) :
    Lim (fun e => f e * g e) (x * y) := by
  intro a ha
  have px : 0 < 1 + |x| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  have py : 0 < 1 + |y| := add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg _)
  obtain ⟨b,hb,hf⟩ := h _ (lt_min zero_lt_one (div_pos (half_pos ha) py))
  obtain ⟨c,hc,hg⟩ := k _ (div_pos (half_pos ha) px)
  refine ⟨_,lt_min hb hc,fun e he t => ?_⟩
  obtain ⟨t1,t2⟩ := lt_min_iff.mp t
  obtain ⟨u,v⟩ := lt_min_iff.mp (hf e he t1)
  have bound : |f e| ≤ 1 + |x| := by
    simpa using (abs_sub_le (f e) x 0).trans (add_le_add_left u.le |x - 0|)
  apply lt_of_le_of_lt (abs_sub_le _ (f e * y) _)
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,mul_comm |f e|]
  have q := (mul_le_mul_of_nonneg_left bound (abs_nonneg (g e - y))).trans_lt
    ((lt_div_iff₀ px).mp (hg e he t2))
  have r := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1))
    (abs_nonneg (f e - x))).trans_lt ((lt_div_iff₀ py).mp v)
  exact (add_lt_add q r).trans_eq (add_halves a)

theorem limInv {g : ℝ → ℝ} {y : ℝ} (k : Lim g y) (p : 0 < y) :
    Lim (fun e => (g e)⁻¹) y⁻¹ := by
  intro a ha
  obtain ⟨b,hb,hg⟩ := k _ (lt_min (half_pos p) (mul_pos ha (mul_pos (half_pos p) p)))
  refine ⟨b,hb,fun e he t => ?_⟩
  obtain ⟨u,v⟩ := lt_min_iff.mp (hg e he t)
  have l : y / 2 ≤ g e := by linarith [(abs_lt.mp u).1]
  have q := (half_pos p).trans_le l
  rw [inv_sub_inv q.ne' p.ne', abs_div, abs_of_pos (mul_pos q p), abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos q p)).mpr
    (v.trans_le (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l p.le) ha.le))

theorem limDiv {f g : ℝ → ℝ} {x y : ℝ} (h : Lim f x) (k : Lim g y) (p : 0 < y) :
    Lim (fun e => f e / g e) (x / y) := by
  simpa only [div_eq_mul_inv] using limMul h (limInv k p)

theorem limSum {α : Type} (S : Finset α) {f : α → ℝ → ℝ} {g : α → ℝ}
    (h : ∀ i ∈ S, Lim (f i) (g i)) : Lim (fun e => ∑ i ∈ S, f i e) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [sum_empty]; exact limConst _
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact limAdd (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem limProd {α : Type} (S : Finset α) {f : α → ℝ → ℝ} {g : α → ℝ}
    (h : ∀ i ∈ S, Lim (f i) (g i)) : Lim (fun e => ∏ i ∈ S, f i e) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [prod_empty]; exact limConst _
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact limMul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem limUnique {f g : ℝ → ℝ} {x y : ℝ} (h : Lim f x) (k : Lim g y)
    (a : ∀ e ∈ Set.Ioo (0:ℝ) 1, f e = g e) : x = y := by
  by_contra q
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr q))
  obtain ⟨b,hb,hf⟩ := h _ p
  obtain ⟨c,hc,hg⟩ := k _ p
  obtain ⟨e,he,h'⟩ := exists_between (lt_min (lt_min hb hc) zero_lt_one)
  obtain ⟨⟨u,v⟩,w⟩ := (and_congr_left' lt_min_iff).mp (lt_min_iff.mp h')
  have r := abs_sub_le x (f e) y
  rw [abs_sub_comm x (f e), a e ⟨he,w⟩] at r
  have t := hf e he u
  rw [a e ⟨he,w⟩] at t
  exact (lt_irrefl _) (r.trans_lt ((add_lt_add t (hg e he v)).trans_eq (add_halves _)))

theorem limBS {f : ℝ → Bool → ℝ} {g : Bool → ℝ}
    (h : ∀ b, Lim (fun e => f e b) (g b)) :
    Lim (fun e => bs (f e)) (bs g) := limAdd (h true) (h false)

theorem posBS {g : Bool → ℝ} (h : ∀ b, 0 < g b) : 0 < bs g := add_pos (h true) (h false)

theorem limF {f : ℝ → Cells ℝ} {g : Cells ℝ}
    (h : ∀ t y a b, Lim (fun e => f e t y a b) (g t y a b))
    (p : ∀ t y a b, 0 < g t y a b) :
    Lim (fun e => valF (f e)) (valF g) := by
  unfold valF
  dsimp only
  apply limBS; intro b; apply limBS; intro a
  apply limMul
  · apply limDiv
    · apply limBS; intro y; exact h _ _ _ _
    · apply limBS; intro c; apply limBS; intro y; exact h _ _ _ _
    · apply posBS; intro c; apply posBS; intro y; exact p _ _ _ _
  apply limMul
  · apply limDiv
    · apply limBS; intro c; apply limBS; intro y; exact h _ _ _ _
    · apply limBS; intro d; apply limBS; intro c; apply limBS; intro y; exact h _ _ _ _
    · apply posBS; intro d; apply posBS; intro c; apply posBS; intro y; exact p _ _ _ _
  apply limBS; intro t
  apply limMul
  · apply limDiv
    · apply limBS; intro d; apply limBS; intro y; exact h _ _ _ _
    · apply limBS; intro s; apply limBS; intro d; apply limBS; intro y; exact h _ _ _ _
    · apply posBS; intro s; apply posBS; intro d; apply posBS; intro y; exact p _ _ _ _
  · apply limDiv
    · exact h _ _ _ _
    · apply limBS; intro y; exact h _ _ _ _
    · apply posBS; intro y; exact p _ _ _ _

theorem limI {f : ℝ → Cells ℝ} {g : Cells ℝ}
    (h : ∀ t y a b, Lim (fun e => f e t y a b) (g t y a b)) :
    Lim (fun e => valI (f e)) (valI g) := by
  unfold valI
  apply limBS; intro b; apply limBS; intro a; exact h _ _ _ _

namespace Net
variable {n : ℕ} (N : Net n) (s : Fin 3 → Fin n) (p : Plan)

theorem card_pos (v : Fin n) : 0 < (Fintype.card (N.V v) : ℝ) := by
  apply Nat.cast_pos.mpr
  unfold V; rw [Fintype.card_fin, card]
  split
  · exact Fintype.card_pos
  · decide

def noisy (e : ℝ) (v : Fin n) (z : N.Full) (b : N.V v) : ℝ :=
  (1-e) * N.raw s p v z b + e / Fintype.card (N.V v)

-- Mixing each table with uniform noise gives a strictly positive model
-- for every noise level in the open unit interval.
def positiveModel (hp : Small p) (e : ℝ) (he : e ∈ Set.Ioo (0 : ℝ) 1) :
    Model N.g N.V where
  cpt := N.noisy s p e
  local_ := by
    intro v z z' a
    funext b
    simp only [noisy,raw,N.fac_local s p v z z' a]
  pos := by
    intro v z b
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr he.2.le) (N.raw_nn s p hp v z b))
      (div_pos he.1 (N.card_pos v))
  norm := by
    intro v z
    simp only [noisy,sum_add_distrib,← mul_sum,N.raw_norm,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (N.card_pos v).ne',mul_one,sub_add_cancel]

def noisyCells (inter : Bool) (e : ℝ) := N.cell (N.trunc (N.noisy s p e) inter)

theorem limCells (hs : ∀ k, (∃ v, N.Hidden v) → N.Hidden (s k)) (hp : N.Routes s p)
    (inter : Bool) (t y a b : Bool) :
    Lim (fun e => N.noisyCells s p inter e t y a b) (cells p inter t y a b : ℝ) := by
  rw [← N.project_raw s p hs hp]
  unfold noisyCells cell trunc
  apply limSum
  intro z _
  apply limProd
  intro v _
  have le : Lim (fun e => e) 0 :=
    fun a ha => ⟨a,ha,fun e he he' => by simpa only [sub_zero,abs_of_pos he] using he'⟩
  have ls : Lim (fun e => 1 - e) 1 := by
    intro a ha
    exact ⟨a,ha,fun e he he' => by simpa [sub_right_comm (1 : ℝ) e, abs_of_pos he]⟩
  have l := limAdd (limMul ls (limConst (N.raw s p v z (z v))))
    (limDiv le (limConst _) (N.card_pos v))
  simp only [one_mul,zero_div,add_zero] at l
  exact l

def Ident := Formula.ValidAll N.g (F.map N.r) (N.r 0) (N.r 1)

-- Validity forces equality of the limits. The role tables keep every
-- observational cell positive, so all conditional ratios converge.
theorem refute (hv : N.Ident)
    (hs : ∀ k, (∃ v, N.Hidden v) → N.Hidden (s k)) (hr : N.Routes s p)
    (hp : Small p) (h : Fail p) : False := by
  have pos (t y a b : Bool) : 0 < (cells p false t y a b : ℝ) :=
    Rat.cast_pos.mpr (cells_pos hp t y a b)
  have H := limF (f := N.noisyCells s p false) (g := fun t y a b => (cells p false t y a b : ℝ))
    (N.limCells s p hs hr false) pos
  have J := limI (f := N.noisyCells s p true) (g := fun t y a b => (cells p true t y a b : ℝ))
    (N.limCells s p hs hr true)
  have e : ∀ e ∈ Set.Ioo (0:ℝ) 1,
      valF (N.noisyCells s p false e) = valI (N.noisyCells s p true e) := by
    intro e he
    let M := N.positiveModel s p hp e he
    let z := N.fill s (fun _ => true) (fun _ _ => false)
    have zt (i) : N.project z i = true := congrFun (N.project_fill s _ _) i
    have q := hv N.card M z
    rw [N.evalF M.joint z (zt 0) (zt 1), N.evalI z (zt 0) (zt 1) M] at q
    have q' : M.joint = N.trunc (N.noisy s p e) false := by
      funext w; simp only [Model.joint, trunc, Bool.false_eq_true, ↓reduceIte, sdiff_empty]; rfl
    rw [q'] at q
    exact q
  have eq := limUnique H J e
  apply h
  apply Rat.cast_injective (α := ℝ)
  simpa only [valF, valI, bs, Rat.cast_add, Rat.cast_mul, Rat.cast_div] using eq

end Net
end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
namespace Net
variable {n : ℕ} (N : Net n)

def spare : Fin n := by
  classical
  exact if h : ∃ v, N.Hidden v then h.choose else N.r 0

theorem spare_h (h : ∃ v, N.Hidden v) : N.Hidden N.spare := by
  unfold spare
  rw [dite_eq_left h]; exact h.choose_spec

theorem byThree {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) :
    ∀ i, P i := by
  intro i; have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases e with rfl|rfl|rfl <;> assumption

theorem byFour {P : R → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ i, P i := by
  intro i; have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases e with rfl|rfl|rfl|rfl <;> assumption

def Goes (s : Fin 3 → Fin n) (i : R) (w : Wire) :=
  N.Feed (N.src s w) (N.r i) ∧ (∀ k, w = .inr k → ∃ u, N.Hidden u)

theorem goD {s : Fin 3 → Fin n} {i j : R} (h : N.D i j) :
    N.Goes s j (.inl i) :=
  ⟨h,fun _ e => nomatch e⟩

theorem goU {s : Fin 3 → Fin n} {j : R} {k : Fin 3}
    (h : N.Hidden (s k)) (a : N.Feed (s k) (N.r j)) : N.Goes s j (.inr k) :=
  ⟨a,fun _ _ => ⟨_,h⟩⟩

theorem consG {P : Wire → Prop} {w : Wire} {l : List Wire} (h : P w)
    (t : ∀ v ∈ l, P v) : ∀ v ∈ w::l, P v := by
  intro v hv; rcases List.mem_cons.mp hv with rfl|hv
  · exact h
  · exact t _ hv

theorem nilG {P : Wire → Prop} : ∀ v ∈ ([] : List Wire), P v := fun _ a => nomatch a

theorem impossible (hv : N.Ident) (s : Fin 3 → Fin n) {p : Plan} (h : Fail p) (hp : Small p)
    (hs : ∀ k, (∃ v, N.Hidden v) → N.Hidden (s k)) (hr : ∀ i, ∀ w ∈ p i, N.Goes s i w) :
    False := N.refute s p hv hs hr hp h

-- Instantiate the transmission construction for the forbidden patterns.
-- These lemmas impose no restrictions on extra edges or hidden vertices.
theorem bad0 (hv : N.Ident) (d01 : N.D 0 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff0 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · apply consG; · exact (N.goD d01)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad1 (hv : N.Ident) (d02 : N.D 0 2) (d12 : N.D 1 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff1 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d02)
    apply consG; · exact (N.goD d12)
    exact nilG
  · exact nilG

theorem bad2 (hv : N.Ident) (d02 : N.D 0 2) (u12 : N.U 1 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u12
  apply N.impossible hv (three v0 N.spare N.spare) diff2 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d02)
    apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad3 (hv : N.Ident) (d20 : N.D 2 0) (d21 : N.D 2 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff3 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad4 (hv : N.Ident) (d12 : N.D 1 2) (d20 : N.D 2 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff4 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    exact nilG
  · exact nilG

theorem bad5 (hv : N.Ident) (d20 : N.D 2 0) (u12 : N.U 1 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u12
  apply N.impossible hv (three v0 N.spare N.spare) diff5 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad6 (hv : N.Ident) (d21 : N.D 2 1) (u02 : N.U 0 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  apply N.impossible hv (three v0 N.spare N.spare) diff6 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad7 (hv : N.Ident) (d12 : N.D 1 2) (u02 : N.U 0 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  apply N.impossible hv (three v0 N.spare N.spare) diff7 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad8 (hv : N.Ident) (u02 : N.U 0 2) (u12 : N.U 1 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  obtain ⟨v1,h1,p1,q1⟩ := u12
  apply N.impossible hv (three v0 v1 N.spare) diff8 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 q1)
    exact nilG
  · exact nilG

theorem bad9 (hv : N.Ident) (d02 : N.D 0 2) (d13 : N.D 1 3) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u23
  apply N.impossible hv (three v0 N.spare N.spare) diff9 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d02)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d13)
    apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad10 (hv : N.Ident) (d02 : N.D 0 2) (u13 : N.U 1 3) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u13
  obtain ⟨v1,h1,p1,q1⟩ := u23
  apply N.impossible hv (three v0 v1 N.spare) diff10 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d02)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad11 (hv : N.Ident) (d20 : N.D 2 0) (d23 : N.D 2 3) (d31 : N.D 3 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff11 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d23)
    exact nilG

theorem bad12 (hv : N.Ident) (d20 : N.D 2 0) (d31 : N.D 3 1) (d32 : N.D 3 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff12 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · exact nilG

theorem bad13 (hv : N.Ident) (d13 : N.D 1 3) (d20 : N.D 2 0) (d32 : N.D 3 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff13 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · apply consG; · exact (N.goD d13)
    exact nilG

theorem bad14 (hv : N.Ident) (d20 : N.D 2 0) (d32 : N.D 3 2) (u13 : N.U 1 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u13
  apply N.impossible hv (three v0 N.spare N.spare) diff14 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad15 (hv : N.Ident) (d20 : N.D 2 0) (d31 : N.D 3 1) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u23
  apply N.impossible hv (three v0 N.spare N.spare) diff15 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d20)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad16 (hv : N.Ident) (d23 : N.D 2 3) (d31 : N.D 3 1) (u02 : N.U 0 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  apply N.impossible hv (three v0 N.spare N.spare) diff16 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d23)
    exact nilG

theorem bad17 (hv : N.Ident) (d13 : N.D 1 3) (u02 : N.U 0 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  obtain ⟨v1,h1,p1,q1⟩ := u23
  apply N.impossible hv (three v0 v1 N.spare) diff17 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goD d13)
    apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad18 (hv : N.Ident) (u02 : N.U 0 2) (u13 : N.U 1 3) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  obtain ⟨v1,h1,p1,q1⟩ := u13
  obtain ⟨v2,h2,p2,q2⟩ := u23
  apply N.impossible hv (three v0 v1 v2) diff18 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact fun _ => h2
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h2 p2)
    exact nilG
  · apply consG; · exact (N.goU h1 q1)
    apply consG; · exact (N.goU h2 q2)
    exact nilG

theorem bad19 (hv : N.Ident) (d10 : N.D 1 0) (d21 : N.D 2 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff19 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad20 (hv : N.Ident) (d10 : N.D 1 0) (d12 : N.D 1 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff20 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    exact nilG
  · exact nilG

theorem bad21 (hv : N.Ident) (d10 : N.D 1 0) (u12 : N.U 1 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u12
  apply N.impossible hv (three v0 N.spare N.spare) diff21 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad22 (hv : N.Ident) (d12 : N.D 1 2) (u01 : N.U 0 1) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  apply N.impossible hv (three v0 N.spare N.spare) diff22 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d12)
    exact nilG
  · exact nilG

theorem bad23 (hv : N.Ident) (d03 : N.D 0 3) (d13 : N.D 1 3) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff23 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d03)
    apply consG; · exact (N.goD d13)
    exact nilG

theorem bad24 (hv : N.Ident) (d03 : N.D 0 3) (u13 : N.U 1 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u13
  apply N.impossible hv (three v0 N.spare N.spare) diff24 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d03)
    apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad25 (hv : N.Ident) (d30 : N.D 3 0) (d31 : N.D 3 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff25 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad26 (hv : N.Ident) (d13 : N.D 1 3) (d30 : N.D 3 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff26 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d13)
    exact nilG

theorem bad27 (hv : N.Ident) (d30 : N.D 3 0) (u13 : N.U 1 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u13
  apply N.impossible hv (three v0 N.spare N.spare) diff27 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad28 (hv : N.Ident) (d31 : N.D 3 1) (u03 : N.U 0 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  apply N.impossible hv (three v0 N.spare N.spare) diff28 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad29 (hv : N.Ident) (d13 : N.D 1 3) (u03 : N.U 0 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  apply N.impossible hv (three v0 N.spare N.spare) diff29 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d13)
    apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad30 (hv : N.Ident) (u03 : N.U 0 3) (u13 : N.U 1 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  obtain ⟨v1,h1,p1,q1⟩ := u13
  apply N.impossible hv (three v0 v1 N.spare) diff30 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h1 p1)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad31 (hv : N.Ident) (d03 : N.D 0 3) (d12 : N.D 1 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u23
  apply N.impossible hv (three v0 N.spare N.spare) diff31 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d03)
    apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad32 (hv : N.Ident) (d03 : N.D 0 3) (u12 : N.U 1 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u12
  obtain ⟨v1,h1,p1,q1⟩ := u23
  apply N.impossible hv (three v0 v1 N.spare) diff32 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goD d03)
    apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad33 (hv : N.Ident) (d21 : N.D 2 1) (d30 : N.D 3 0) (d32 : N.D 3 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff33 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · exact nilG

theorem bad34 (hv : N.Ident) (d21 : N.D 2 1) (d23 : N.D 2 3) (d30 : N.D 3 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff34 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d23)
    exact nilG

theorem bad35 (hv : N.Ident) (d12 : N.D 1 2) (d23 : N.D 2 3) (d30 : N.D 3 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff35 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    exact nilG
  · apply consG; · exact (N.goD d23)
    exact nilG

theorem bad36 (hv : N.Ident) (d23 : N.D 2 3) (d30 : N.D 3 0) (u12 : N.U 1 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u12
  apply N.impossible hv (three v0 N.spare N.spare) diff36 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d23)
    exact nilG

theorem bad37 (hv : N.Ident) (d21 : N.D 2 1) (d30 : N.D 3 0) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u23
  apply N.impossible hv (three v0 N.spare N.spare) diff37 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad38 (hv : N.Ident) (d21 : N.D 2 1) (d32 : N.D 3 2) (u03 : N.U 0 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  apply N.impossible hv (three v0 N.spare N.spare) diff38 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goD d21)
    exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad39 (hv : N.Ident) (d12 : N.D 1 2) (u03 : N.U 0 3) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  obtain ⟨v1,h1,p1,q1⟩ := u23
  apply N.impossible hv (three v0 v1 N.spare) diff39 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d12)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad40 (hv : N.Ident) (u03 : N.U 0 3) (u12 : N.U 1 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  obtain ⟨v1,h1,p1,q1⟩ := u12
  obtain ⟨v2,h2,p2,q2⟩ := u23
  apply N.impossible hv (three v0 v1 v2) diff40 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact fun _ => h2
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h1 q1)
    apply consG; · exact (N.goU h2 p2)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h2 q2)
    exact nilG

theorem bad41 (hv : N.Ident) (d10 : N.D 1 0) (d31 : N.D 3 1) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff41 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · apply consG; · exact (N.goD d31)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad42 (hv : N.Ident) (d10 : N.D 1 0) (d13 : N.D 1 3) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff42 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d13)
    exact nilG

theorem bad43 (hv : N.Ident) (d10 : N.D 1 0) (u13 : N.U 1 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u13
  apply N.impossible hv (three v0 N.spare N.spare) diff43 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad44 (hv : N.Ident) (d13 : N.D 1 3) (u01 : N.U 0 1) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  apply N.impossible hv (three v0 N.spare N.spare) diff44 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d13)
    exact nilG

theorem bad45 (hv : N.Ident) (d02 : N.D 0 2) (d10 : N.D 1 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff45 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d02)
    exact nilG
  · exact nilG

theorem bad46 (hv : N.Ident) (d03 : N.D 0 3) (d10 : N.D 1 0) (d32 : N.D 3 2) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff46 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · apply consG; · exact (N.goD d03)
    exact nilG

theorem bad47 (hv : N.Ident) (d10 : N.D 1 0) (d30 : N.D 3 0) : False := by
  apply N.impossible hv (three N.spare N.spare N.spare) diff47 (by decide)
  · apply byThree
    · exact N.spare_h
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    apply consG; · exact (N.goD d30)
    exact nilG
  · exact nilG
  · exact nilG
  · exact nilG

theorem bad48 (hv : N.Ident) (d10 : N.D 1 0) (u03 : N.U 0 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u03
  apply N.impossible hv (three v0 N.spare N.spare) diff48 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG

theorem bad49 (hv : N.Ident) (d10 : N.D 1 0) (d32 : N.D 3 2) (u02 : N.U 0 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  apply N.impossible hv (three v0 N.spare N.spare) diff49 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goD d32)
    apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG

theorem bad50 (hv : N.Ident) (d10 : N.D 1 0) (u02 : N.U 0 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u02
  obtain ⟨v1,h1,p1,q1⟩ := u23
  apply N.impossible hv (three v0 v1 N.spare) diff50 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d10)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h0 q0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad51 (hv : N.Ident) (d02 : N.D 0 2) (u01 : N.U 0 1) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  apply N.impossible hv (three v0 N.spare N.spare) diff51 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d02)
    exact nilG
  · exact nilG

theorem bad52 (hv : N.Ident) (d03 : N.D 0 3) (d32 : N.D 3 2) (u01 : N.U 0 1) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  apply N.impossible hv (three v0 N.spare N.spare) diff52 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d32)
    exact nilG
  · apply consG; · exact (N.goD d03)
    exact nilG

theorem bad53 (hv : N.Ident) (d30 : N.D 3 0) (u01 : N.U 0 1) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  apply N.impossible hv (three v0 N.spare N.spare) diff53 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact N.spare_h
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goD d30)
    apply consG; · exact (N.goU h0 p0)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG
  · exact nilG

theorem bad54 (hv : N.Ident) (u01 : N.U 0 1) (u03 : N.U 0 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  obtain ⟨v1,h1,p1,q1⟩ := u03
  apply N.impossible hv (three v0 v1 N.spare) diff54 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · exact nilG
  · apply consG; · exact (N.goU h1 q1)
    exact nilG

theorem bad55 (hv : N.Ident) (d32 : N.D 3 2) (u01 : N.U 0 1) (u02 : N.U 0 2) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  obtain ⟨v1,h1,p1,q1⟩ := u02
  apply N.impossible hv (three v0 v1 N.spare) diff55 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact N.spare_h
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goD d32)
    apply consG; · exact (N.goU h1 q1)
    exact nilG
  · exact nilG

theorem bad56 (hv : N.Ident) (u01 : N.U 0 1) (u02 : N.U 0 2) (u23 : N.U 2 3) : False := by
  obtain ⟨v0,h0,p0,q0⟩ := u01
  obtain ⟨v1,h1,p1,q1⟩ := u02
  obtain ⟨v2,h2,p2,q2⟩ := u23
  apply N.impossible hv (three v0 v1 v2) diff56 (by decide)
  · apply byThree
    · exact fun _ => h0
    · exact fun _ => h1
    · exact fun _ => h2
  apply byFour
  · apply consG; · exact (N.goU h0 p0)
    apply consG; · exact (N.goU h1 p1)
    exact nilG
  · apply consG; · exact (N.goU h0 q0)
    exact nilG
  · apply consG; · exact (N.goU h1 q1)
    apply consG; · exact (N.goU h2 p2)
    exact nilG
  · apply consG; · exact (N.goU h2 q2)
    exact nilG

end Net
end

set_option maxHeartbeats 10000000
set_option maxRecDepth 5000
namespace Net
variable {n : ℕ} (N : Net n)

-- Use only the presence or absence of the individual transmissions
-- needed for a contradiction or for one of the moral graph cuts.
theorem classify (hv : N.Ident) : C.Holds N.g N.r := by
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,insert_empty_eq,bar_empty,under_empty]
  by_cases d10 : N.D 1 0
  · by_cases d30 : N.D 3 0
    · exact False.elim (N.bad47 hv d10 d30)
    by_cases d12 : N.D 1 2
    · exact False.elim (N.bad20 hv d10 d12)
    by_cases d13 : N.D 1 3
    · exact False.elim (N.bad42 hv d10 d13)
    by_cases d02 : N.D 0 2
    · exact False.elim (N.bad45 hv d02 d10)
    by_cases d32 : N.D 3 2
    · by_cases d03 : N.D 0 3
      · exact False.elim (N.bad46 hv d03 d10 d32)
      by_cases u02 : N.U 0 2
      · exact False.elim (N.bad49 hv d10 d32 u02)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad48 hv d10 u03)
      by_cases d20 : N.D 2 0
      · by_cases d31 : N.D 3 1
        · exact False.elim (N.bad12 hv d20 d31 d32)
        by_cases d01 : N.D 0 1
        · exact False.elim (N.bad0 hv d01)
        by_cases d21 : N.D 2 1
        · exact False.elim (N.bad3 hv d20 d21)
        by_cases u12 : N.U 1 2
        · exact False.elim (N.bad5 hv d20 u12)
        by_cases u13 : N.U 1 3
        · exact False.elim (N.bad14 hv d20 d32 u13)
        exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut18 d01 d02 d03 d12 d13 d21 d31 u12 u13)), (N.cut20 d01 d02 d03)⟩)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad19 hv d10 d21)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.bad41 hv d10 d31)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad21 hv d10 u12)
      by_cases u13 : N.U 1 3
      · exact False.elim (N.bad43 hv d10 u13)
      exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut18 d01 d02 d03 d12 d13 d21 d31 u12 u13)), (N.cut20 d01 d02 d03)⟩)
    by_cases d31 : N.D 3 1
    · exact False.elim (N.bad41 hv d10 d31)
    by_cases u12 : N.U 1 2
    · exact False.elim (N.bad21 hv d10 u12)
    by_cases u13 : N.U 1 3
    · exact False.elim (N.bad43 hv d10 u13)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases d21 : N.D 2 1
    · exact False.elim (N.bad19 hv d10 d21)
    by_cases u03 : N.U 0 3
    · exact False.elim (N.bad48 hv d10 u03)
    by_cases u02 : N.U 0 2
    · by_cases u23 : N.U 2 3
      · exact False.elim (N.bad50 hv d10 u02 u23)
      exact .inr (.inl ⟨(.inr (N.cut14 d13 d30 d31 d32 u03 u13 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
    exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
  by_cases d30 : N.D 3 0
  · by_cases d13 : N.D 1 3
    · exact False.elim (N.bad26 hv d13 d30)
    by_cases d12 : N.D 1 2
    · by_cases d20 : N.D 2 0
      · exact False.elim (N.bad4 hv d12 d20)
      by_cases d23 : N.D 2 3
      · exact False.elim (N.bad35 hv d12 d23 d30)
      by_cases u01 : N.U 0 1
      · exact False.elim (N.bad22 hv d12 u01)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.cycle12 d12 d21)
      by_cases u13 : N.U 1 3
      · exact False.elim (N.bad27 hv d30 u13)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.cycle03 d03 d30)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.bad1 hv d02 d12)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.bad25 hv d30 d31)
      by_cases u02 : N.U 0 2
      · exact False.elim (N.bad7 hv d12 u02)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases u23 : N.U 2 3
      · by_cases u03 : N.U 0 3
        · exact False.elim (N.bad39 hv d12 u03 u23)
        exact .inl ⟨(N.cut1 d01 d02 d03 d10 u01 u02 u03), (N.cut9 d10 d13 d20 d21 d23 d31 u01 u13)⟩
      exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut9 d10 d13 d20 d21 d23 d31 u01 u13)⟩
    by_cases u01 : N.U 0 1
    · exact False.elim (N.bad53 hv d30 u01)
    by_cases u13 : N.U 1 3
    · exact False.elim (N.bad27 hv d30 u13)
    by_cases d21 : N.D 2 1
    · by_cases d20 : N.D 2 0
      · exact False.elim (N.bad3 hv d20 d21)
      by_cases d23 : N.D 2 3
      · exact False.elim (N.bad34 hv d21 d23 d30)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.bad25 hv d30 d31)
      by_cases d32 : N.D 3 2
      · exact False.elim (N.bad33 hv d21 d30 d32)
      by_cases u02 : N.U 0 2
      · exact False.elim (N.bad6 hv d21 u02)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad37 hv d21 d30 u23)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d02 : N.D 0 2
      · by_cases u12 : N.U 1 2
        · exact False.elim (N.bad2 hv d02 u12)
        exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut11 d10 d13 d20 d23 d31 d32 u01 u02 u13 u23)⟩
      exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut11 d10 d13 d20 d23 d31 d32 u01 u02 u13 u23)⟩
    by_cases d31 : N.D 3 1
    · exact False.elim (N.bad25 hv d30 d31)
    by_cases u12 : N.U 1 2
    · by_cases d02 : N.D 0 2
      · exact False.elim (N.bad2 hv d02 u12)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.cycle03 d03 d30)
      by_cases d23 : N.D 2 3
      · exact False.elim (N.bad36 hv d23 d30 u12)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d20 : N.D 2 0
      · exact False.elim (N.bad5 hv d20 u12)
      by_cases u02 : N.U 0 2
      · exact False.elim (N.bad8 hv u02 u12)
      by_cases u23 : N.U 2 3
      · by_cases u03 : N.U 0 3
        · exact False.elim (N.bad40 hv u03 u12 u23)
        exact .inl ⟨(N.cut1 d01 d02 d03 d10 u01 u02 u03), (N.cut9 d10 d13 d20 d21 d23 d31 u01 u13)⟩
      exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut9 d10 d13 d20 d21 d23 d31 u01 u13)⟩
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut10 d10 d12 d13 d21 d31 u01 u12 u13)⟩
  by_cases d20 : N.D 2 0
  · by_cases d12 : N.D 1 2
    · exact False.elim (N.bad4 hv d12 d20)
    by_cases d32 : N.D 3 2
    · by_cases d13 : N.D 1 3
      · exact False.elim (N.bad13 hv d13 d20 d32)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.bad12 hv d20 d31 d32)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad5 hv d20 u12)
      by_cases u13 : N.U 1 3
      · exact False.elim (N.bad14 hv d20 d32 u13)
      by_cases u01 : N.U 0 1
      · by_cases d02 : N.D 0 2
        · exact False.elim (N.bad51 hv d02 u01)
        by_cases d03 : N.D 0 3
        · exact False.elim (N.bad52 hv d03 d32 u01)
        by_cases d21 : N.D 2 1
        · exact False.elim (N.bad3 hv d20 d21)
        by_cases u02 : N.U 0 2
        · exact False.elim (N.bad55 hv d32 u01 u02)
        by_cases d01 : N.D 0 1
        · exact False.elim (N.bad0 hv d01)
        by_cases u03 : N.U 0 3
        · exact False.elim (N.bad54 hv u01 u03)
        exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut18 d01 d02 d03 d12 d13 d21 d31 u12 u13)), (N.cut20 d01 d02 d03)⟩)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad3 hv d20 d21)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut10 d10 d12 d13 d21 d31 u01 u12 u13)⟩
    by_cases u12 : N.U 1 2
    · exact False.elim (N.bad5 hv d20 u12)
    by_cases d13 : N.D 1 3
    · by_cases d31 : N.D 3 1
      · exact False.elim (N.cycle13 d13 d31)
      by_cases u01 : N.U 0 1
      · exact False.elim (N.bad44 hv d13 u01)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.cycle02 d02 d20)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.bad23 hv d03 d13)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad3 hv d20 d21)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad29 hv d13 u03)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases u23 : N.U 2 3
      · by_cases u02 : N.U 0 2
        · exact False.elim (N.bad17 hv d13 u02 u23)
        exact .inl ⟨(N.cut1 d01 d02 d03 d10 u01 u02 u03), (N.cut8 d10 d12 d21 d30 d31 d32 u01 u12)⟩
      exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut8 d10 d12 d21 d30 d31 d32 u01 u12)⟩
    by_cases d31 : N.D 3 1
    · by_cases u03 : N.U 0 3
      · exact False.elim (N.bad28 hv d31 u03)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad15 hv d20 d31 u23)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad3 hv d20 d21)
      by_cases d23 : N.D 2 3
      · exact False.elim (N.bad11 hv d20 d23 d31)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.cycle02 d02 d20)
      by_cases d03 : N.D 0 3
      · by_cases u13 : N.U 1 3
        · exact False.elim (N.bad24 hv d03 u13)
        exact .inr (.inr ⟨(N.cut23 d02 d12 d32), (N.ancD d03), (N.cut25 d10 d12 d13 d30 d32 u03 u23), (N.cut26 d13 u03 u13 u23), (N.cut28 d01 d02), (.inr (N.cut31 d12 d21 d23 d32 u12 u23))⟩)
      exact .inr (.inl ⟨(.inl (N.cut12 d03 d10 d12 d13 d30 d32 u03 u23)), (.inr (N.cut19 d01 d02 d03 d12 d21 d23 d32 u12 u23)), (N.cut22 d01 d03 d21 d23)⟩)
    by_cases d21 : N.D 2 1
    · exact False.elim (N.bad3 hv d20 d21)
    by_cases u13 : N.U 1 3
    · by_cases d02 : N.D 0 2
      · exact False.elim (N.cycle02 d02 d20)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad30 hv u03 u13)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.bad24 hv d03 u13)
      by_cases u23 : N.U 2 3
      · by_cases u02 : N.U 0 2
        · exact False.elim (N.bad18 hv u02 u13 u23)
        exact .inr (.inl ⟨(.inl (N.cut13 d02 d03 d10 d12 d13 d30 u02 u03)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
      exact .inr (.inl ⟨(.inl (N.cut12 d03 d10 d12 d13 d30 d32 u03 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases u01 : N.U 0 1
    · by_cases d02 : N.D 0 2
      · exact False.elim (N.bad51 hv d02 u01)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad54 hv u01 u03)
      by_cases d03 : N.D 0 3
      · by_cases u23 : N.U 2 3
        · by_cases u02 : N.U 0 2
          · exact False.elim (N.bad56 hv u01 u02 u23)
          exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
        exact .inr (.inl ⟨(.inr (N.cut14 d13 d30 d31 d32 u03 u13 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
      by_cases u02 : N.U 0 2
      · by_cases u23 : N.U 2 3
        · exact False.elim (N.bad56 hv u01 u02 u23)
        exact .inr (.inl ⟨(.inr (N.cut14 d13 d30 d31 d32 u03 u13 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
      exact .inr (.inl ⟨(.inr (N.cut15 d12 d13 d30 d31 u02 u03 u12 u13)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
    exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut10 d10 d12 d13 d21 d31 u01 u12 u13)⟩
  by_cases u01 : N.U 0 1
  · by_cases d12 : N.D 1 2
    · exact False.elim (N.bad22 hv d12 u01)
    by_cases d13 : N.D 1 3
    · exact False.elim (N.bad44 hv d13 u01)
    by_cases u03 : N.U 0 3
    · exact False.elim (N.bad54 hv u01 u03)
    by_cases u02 : N.U 0 2
    · by_cases d32 : N.D 3 2
      · exact False.elim (N.bad55 hv d32 u01 u02)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad56 hv u01 u02 u23)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.bad51 hv d02 u01)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad6 hv d21 u02)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad8 hv u02 u12)
      by_cases d03 : N.D 0 3
      · by_cases u13 : N.U 1 3
        · exact False.elim (N.bad24 hv d03 u13)
        by_cases d31 : N.D 3 1
        · by_cases d23 : N.D 2 3
          · exact False.elim (N.bad16 hv d23 d31 u02)
          exact .inr (.inr ⟨(N.cut23 d02 d12 d32), (N.ancD d03), (N.cut25 d10 d12 d13 d30 d32 u03 u23), (N.cut26 d13 u03 u13 u23), (N.cut28 d01 d02), (.inr (N.cut31 d12 d21 d23 d32 u12 u23))⟩)
        exact .inr (.inl ⟨(.inr (N.cut14 d13 d30 d31 d32 u03 u13 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
      by_cases d31 : N.D 3 1
      · by_cases d23 : N.D 2 3
        · exact False.elim (N.bad16 hv d23 d31 u02)
        exact .inr (.inl ⟨(.inl (N.cut12 d03 d10 d12 d13 d30 d32 u03 u23)), (.inr (N.cut19 d01 d02 d03 d12 d21 d23 d32 u12 u23)), (N.cut22 d01 d03 d21 d23)⟩)
      exact .inr (.inl ⟨(.inl (N.cut12 d03 d10 d12 d13 d30 d32 u03 u23)), (.inr (N.cut17 d01 d02 d12 d21 d31 d32 u12)), (N.cut21 d01 d02 d31 d32)⟩)
    by_cases d02 : N.D 0 2
    · exact False.elim (N.bad51 hv d02 u01)
    by_cases d03 : N.D 0 3
    · by_cases d32 : N.D 3 2
      · exact False.elim (N.bad52 hv d03 d32 u01)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases u13 : N.U 1 3
      · exact False.elim (N.bad24 hv d03 u13)
      by_cases u12 : N.U 1 2
      · by_cases u23 : N.U 2 3
        · exact False.elim (N.bad32 hv d03 u12 u23)
        exact .inr (.inr ⟨(N.cut23 d02 d12 d32), (N.ancD d03), (N.cut25 d10 d12 d13 d30 d32 u03 u23), (N.cut26 d13 u03 u13 u23), (N.cut28 d01 d02), (.inl (N.cut30 d02 d10 d12 d20 d30 d32 u02))⟩)
      exact .inr (.inr ⟨(N.cut23 d02 d12 d32), (N.ancD d03), (N.cut24 d10 d12 d13 d30 u02 u03), (N.cut27 d12 d13 u02 u03 u12 u13), (N.cut29 d01 d12 d32 u12), (.inl (N.cut30 d02 d10 d12 d20 d30 d32 u02))⟩)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    exact .inr (.inl ⟨(.inl (N.cut13 d02 d03 d10 d12 d13 d30 u02 u03)), (.inl (N.cut16 d02 d03 d10 d12 d13 d20 d30 u02 u03)), (N.cut20 d01 d02 d03)⟩)
  by_cases u02 : N.U 0 2
  · by_cases d12 : N.D 1 2
    · exact False.elim (N.bad7 hv d12 u02)
    by_cases d13 : N.D 1 3
    · by_cases u23 : N.U 2 3
      · exact False.elim (N.bad17 hv d13 u02 u23)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad29 hv d13 u03)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.bad23 hv d03 d13)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad6 hv d21 u02)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad8 hv u02 u12)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.cycle13 d13 d31)
      exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut4 d10 d20 d21 d30 d31 u01)⟩
    by_cases u12 : N.U 1 2
    · exact False.elim (N.bad8 hv u02 u12)
    by_cases u13 : N.U 1 3
    · by_cases u03 : N.U 0 3
      · exact False.elim (N.bad30 hv u03 u13)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad18 hv u02 u13 u23)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d03 : N.D 0 3
      · exact False.elim (N.bad24 hv d03 u13)
      by_cases d21 : N.D 2 1
      · exact False.elim (N.bad6 hv d21 u02)
      by_cases d23 : N.D 2 3
      · by_cases d31 : N.D 3 1
        · exact False.elim (N.bad16 hv d23 d31 u02)
        exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut4 d10 d20 d21 d30 d31 u01)⟩
      exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut7 d10 d20 d21 d23 d30 u01 u03)⟩
    by_cases d21 : N.D 2 1
    · exact False.elim (N.bad6 hv d21 u02)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases d31 : N.D 3 1
    · by_cases d23 : N.D 2 3
      · exact False.elim (N.bad16 hv d23 d31 u02)
      by_cases u03 : N.U 0 3
      · exact False.elim (N.bad28 hv d31 u03)
      exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut7 d10 d20 d21 d23 d30 u01 u03)⟩
    exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut10 d10 d12 d13 d21 d31 u01 u12 u13)⟩
  by_cases u03 : N.U 0 3
  · by_cases d13 : N.D 1 3
    · exact False.elim (N.bad29 hv d13 u03)
    by_cases d12 : N.D 1 2
    · by_cases u23 : N.U 2 3
      · exact False.elim (N.bad39 hv d12 u03 u23)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.bad1 hv d02 d12)
      by_cases d31 : N.D 3 1
      · exact False.elim (N.bad28 hv d31 u03)
      by_cases u13 : N.U 1 3
      · exact False.elim (N.bad30 hv u03 u13)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases d32 : N.D 3 2
      · by_cases d21 : N.D 2 1
        · exact False.elim (N.bad38 hv d21 d32 u03)
        exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut4 d10 d20 d21 d30 d31 u01)⟩
      exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut6 d10 d20 d30 d31 d32 u01 u02)⟩
    by_cases u13 : N.U 1 3
    · exact False.elim (N.bad30 hv u03 u13)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases d31 : N.D 3 1
    · exact False.elim (N.bad28 hv d31 u03)
    by_cases u12 : N.U 1 2
    · by_cases u23 : N.U 2 3
      · exact False.elim (N.bad40 hv u03 u12 u23)
      by_cases d02 : N.D 0 2
      · exact False.elim (N.bad2 hv d02 u12)
      by_cases d32 : N.D 3 2
      · by_cases d21 : N.D 2 1
        · exact False.elim (N.bad38 hv d21 d32 u03)
        exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut4 d10 d20 d21 d30 d31 u01)⟩
      exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut6 d10 d20 d30 d31 d32 u01 u02)⟩
    by_cases d32 : N.D 3 2
    · by_cases d21 : N.D 2 1
      · exact False.elim (N.bad38 hv d21 d32 u03)
      exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut10 d10 d12 d13 d21 d31 u01 u12 u13)⟩
    exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut6 d10 d20 d30 d31 d32 u01 u02)⟩
  by_cases d02 : N.D 0 2
  · by_cases d12 : N.D 1 2
    · exact False.elim (N.bad1 hv d02 d12)
    by_cases d13 : N.D 1 3
    · by_cases d03 : N.D 0 3
      · exact False.elim (N.bad23 hv d03 d13)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad9 hv d02 d13 u23)
      by_cases d01 : N.D 0 1
      · exact False.elim (N.bad0 hv d01)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad2 hv d02 u12)
      exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut5 d10 d20 d30 u01 u02 u03)⟩
    by_cases u12 : N.U 1 2
    · exact False.elim (N.bad2 hv d02 u12)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases u13 : N.U 1 3
    · by_cases d03 : N.D 0 3
      · exact False.elim (N.bad24 hv d03 u13)
      by_cases u23 : N.U 2 3
      · exact False.elim (N.bad10 hv d02 u13 u23)
      exact .inl ⟨(N.cut2 d01 d03 d10 d12 u01 u03 u12 u23), (N.cut5 d10 d20 d30 u01 u02 u03)⟩
    exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut5 d10 d20 d30 u01 u02 u03)⟩
  by_cases d03 : N.D 0 3
  · by_cases d13 : N.D 1 3
    · exact False.elim (N.bad23 hv d03 d13)
    by_cases d01 : N.D 0 1
    · exact False.elim (N.bad0 hv d01)
    by_cases u13 : N.U 1 3
    · exact False.elim (N.bad24 hv d03 u13)
    by_cases u23 : N.U 2 3
    · by_cases d12 : N.D 1 2
      · exact False.elim (N.bad31 hv d03 d12 u23)
      by_cases u12 : N.U 1 2
      · exact False.elim (N.bad32 hv d03 u12 u23)
      exact .inl ⟨(N.cut0 d01 d10 d12 d13 u01 u12 u13), (N.cut5 d10 d20 d30 u01 u02 u03)⟩
    exact .inl ⟨(N.cut3 d01 d02 d10 d13 u01 u02 u13 u23), (N.cut5 d10 d20 d30 u01 u02 u03)⟩
  by_cases d01 : N.D 0 1
  · exact False.elim (N.bad0 hv d01)
  exact .inl ⟨(N.cut1 d01 d02 d03 d10 u01 u02 u03), (N.cut5 d10 d20 d30 u01 u02 u03)⟩

end Net

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  obtain ⟨rank,hRank⟩ := hg
  exact Net.classify ⟨G,r,hr,rank,hRank⟩ hv


end IdTheory.Discovered.Shape15

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.C :=
  IdTheory.Discovered.Shape15.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape15.necessary

#print axioms IdTheory.Discovered.Shape15.necessary
