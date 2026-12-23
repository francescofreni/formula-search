import IdTheory
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Instances.Real.Lemmas

namespace IdTheory.Discovered.Shape09

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b | t) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, {0}), (1, {2, 3})] }

/-- The criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))
private def roleGraph {k : ℕ} (edges : List (Fin k × Fin k)) : Graph (Fin k) :=
  fun i => (edges.filter fun e => e.2 == i).toFinset.image Prod.fst

private def witnessProb {k : ℕ} (H : Graph (Fin k)) (i : Fin k) (x : Fin k → Fin 2) : ℚ :=
  let s := ∑ j ∈ H i, (j.val + 1) * (x j).val
  ((1 + ((3 * i.val + 2) * (1 + s + s * s)) % 13 : ℕ) : ℚ) / 15

private def witnessModel {k : ℕ} (H : Graph (Fin k)) : RatModel H (fun _ => Fin 2) where
  cpt i x v := if v = 0 then witnessProb H i x else 1 - witnessProb H i x
  local_ i x x' hx := by
    have h : (∑ j ∈ H i, (j.val + 1) * (x j).val) =
        ∑ j ∈ H i, (j.val + 1) * (x' j).val := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hx j hj]
    funext v
    simp only [witnessProb, h]
  pos i x v := by
    unfold witnessProb
    let s := ∑ j ∈ H i, (j.val + 1) * (x j).val
    have hh := Nat.mod_lt ((3 * i.val + 2) * (1 + s + s * s)) (by decide : 0 < 13)
    split_ifs
    · positivity
    · rw [sub_pos, div_lt_iff₀ (by norm_num : (0 : ℚ) < 15)]
      norm_num
      exact_mod_cast (by omega : 1 + ((3 * i.val + 2) * (1 + s + s * s)) % 13 < 15)
  norm i x := by simp [Fin.sum_univ_two]


private def smallBinding (k : ℕ) : Fin 4 → Fin (4 + k) :=
  Fin.castLE (by omega)

private def witnessGap {k : ℕ} (edges : List (Fin (4 + k) × Fin (4 + k))) : Prop :=
  let M := witnessModel (roleGraph edges)
  let x : Fin (4 + k) → Fin 2 := fun _ => 0
  (F.map (smallBinding k)).eval M.joint x ≠ marg (M.doJoint {0} x) {1} x

private instance {k : ℕ} (edges : List (Fin (4 + k) × Fin (4 + k))) :
    Decidable (witnessGap edges) := by
  unfold witnessGap
  infer_instance

private def swapped {k : ℕ} (es : List (Fin (4 + k) × Fin (4 + k))) :
    List (Fin (4 + k) × Fin (4 + k)) :=
  let s := fun i : Fin (4 + k) => if i = 2 then 3 else if i = 3 then 2 else i
  es.map fun (i, j) => (s i, s j)

private def directedEdges : List (List (Fin 4 × Fin 4)) :=
  [[(0, 1)], [(0, 2), (1, 0)], [(0, 2), (1, 2)], [(1, 0), (1, 2)],
   [(1, 2), (1, 3)], [(1, 2), (2, 0)], [(1, 0), (2, 1)], [(1, 3), (2, 1)],
   [(2, 0), (2, 1)], [(1, 3), (2, 3)], [(1, 2), (2, 3), (3, 0)],
   [(2, 1), (2, 3), (3, 0)], [(2, 0), (2, 3), (3, 1)], [(2, 1), (2, 3), (3, 1)]]

private def oneCommonParentEdges : List (List (Fin 5 × Fin 5)) :=
  [[(0, 2), (4, 0), (4, 1)], [(1, 2), (4, 0), (4, 1)], [(1, 2), (4, 0), (4, 2)],
   [(2, 1), (4, 0), (4, 2)], [(0, 2), (4, 1), (4, 2)], [(1, 0), (4, 1), (4, 2)],
   [(1, 3), (4, 1), (4, 2)], [(2, 0), (4, 1), (4, 2)], [(3, 2), (4, 1), (4, 2)],
   [(1, 2), (4, 2), (4, 3)], [(2, 3), (3, 1), (4, 0), (4, 2)],
   [(2, 3), (3, 0), (4, 1), (4, 2)], [(2, 3), (3, 1), (4, 1), (4, 2)],
   [(2, 1), (3, 0), (4, 2), (4, 3)], [(2, 1), (3, 1), (4, 2), (4, 3)]]

private def twoCommonParentEdges : List (List (Fin 6 × Fin 6)) :=
  [[(4, 0), (4, 2), (5, 1), (5, 2)], [(4, 1), (4, 2), (5, 2), (5, 3)]]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem directedGaps :
    ∀ es ∈ directedEdges ++ directedEdges.map (swapped (k := 0)), witnessGap (k := 0) es := by
  intro es he
  exact of_decide_eq_true ((List.all_eq_true (p := fun ps => decide (witnessGap (k := 0) ps))).mp (by decide +kernel) es he)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem oneCommonParentGaps :
    ∀ es ∈ oneCommonParentEdges ++ oneCommonParentEdges.map (swapped (k := 1)),
      witnessGap (k := 1) es := by
  intro es he
  exact of_decide_eq_true ((List.all_eq_true (p := fun ps => decide (witnessGap (k := 1) ps))).mp (by decide +kernel) es he)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
private theorem twoCommonParentGaps :
    ∀ es ∈ twoCommonParentEdges ++ twoCommonParentEdges.map (swapped (k := 2)),
      witnessGap (k := 2) es := by
  intro es he
  exact of_decide_eq_true ((List.all_eq_true (p := fun ps => decide (witnessGap (k := 2) ps))).mp (by decide +kernel) es he)

private theorem smallBinding_zero (k : ℕ) : smallBinding k 0 = 0 := by
  apply Fin.ext
  simp [smallBinding]

private theorem smallBinding_one (k : ℕ) : smallBinding k 1 = 1 := by
  apply Fin.ext
  change 1 = 1 % (4 + k)
  exact (Nat.mod_eq_of_lt (by omega)).symm

inductive Obstruction : (k : ℕ) → List (Fin (4 + k) × Fin (4 + k)) → Prop
  | directed {es} : es ∈ directedEdges ++ directedEdges.map (swapped (k := 0)) →
      Obstruction 0 es
  | oneCommonParent {es} :
      es ∈ oneCommonParentEdges ++ oneCommonParentEdges.map (swapped (k := 1)) →
      Obstruction 1 es
  | twoCommonParents {es} :
      es ∈ twoCommonParentEdges ++ twoCommonParentEdges.map (swapped (k := 2)) →
      Obstruction 2 es

private def Hidden {ι : Type*} (r : Fin 4 → ι) (u : ι) : Prop :=
  u ∉ Set.range r

private inductive FirstRole {ι : Type*} (G : Graph ι) (r : Fin 4 → ι) :
    ι → Fin 4 → Prop
  | here (j) : FirstRole G r (r j) j
  | next {u v j} : Hidden r u → u ∈ G v → FirstRole G r v j → FirstRole G r u j

private def Directed {ι : Type*} (G : Graph ι) (r : Fin 4 → ι) (i j : Fin 4) : Prop :=
  ∃ u, r i ∈ G u ∧ FirstRole G r u j

private def Shared {ι : Type*} (G : Graph ι) (r : Fin 4 → ι) (i j : Fin 4) : Prop :=
  ∃ u, Hidden r u ∧ FirstRole G r u i ∧ FirstRole G r u j

private theorem firstRole_bound {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    (hr : Function.Injective r) {i j} (h : FirstRole G r (r i) j) : i = j := by
  have aux {u j} (h : FirstRole G r u j) (e : u = r i) : i = j := by
    cases h with
    | here => exact hr e.symm
    | next h _ _ => exact (h ⟨i, e.symm⟩).elim
  exact aux h rfl

private theorem firstRole_sub {ι : Type*} {G H : Graph ι} {r : Fin 4 → ι}
    {u j} (h : FirstRole G r u j) (hGH : G.Sub H) : FirstRole H r u j := by
  induction h with
  | here => exact .here _
  | next h₁ h₂ _ ih => exact .next h₁ (hGH _ h₂) ih

private theorem projected_under_dir {ι : Type*} [DecidableEq ι] {G : Graph ι} {r : Fin 4 → ι}
    {i j} (h : Directed (under G {r 0}) r i j) : i ≠ 0 ∧ Directed G r i j := by
  obtain ⟨u, he, ht⟩ := h
  have hsub : (under G {r 0}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  exact ⟨fun hi => (mem_sdiff.mp he).2 (hi ▸ mem_singleton_self _),
    u, hsub _ he, firstRole_sub ht hsub⟩

private theorem projected_under_share {ι : Type*} [DecidableEq ι] {G : Graph ι} {r : Fin 4 → ι}
    {i j} (h : Shared (under G {r 0}) r i j) : Shared G r i j := by
  obtain ⟨u, hu, h₁, h₂⟩ := h
  have hsub : (under G {r 0}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  exact ⟨u, hu, firstRole_sub h₁ hsub, firstRole_sub h₂ hsub⟩

private theorem firstRole_rank {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {rank : ι → ℕ} (hG : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {u j} (h : FirstRole G r u j) : rank u ≤ rank (r j) := by
  induction h with
  | here => exact le_rfl
  | next _ he _ ih => exact (hG _ _ he).le.trans ih

private theorem projected_rank {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {rank : ι → ℕ} (hG : ∀ i, ∀ j ∈ G i, rank j < rank i) {i j}
    (h : Directed G r i j) : rank (r i) < rank (r j) := by
  obtain ⟨u, he, hu⟩ := h
  exact (hG _ _ he).trans_le (firstRole_rank hG hu)

private theorem ancestor_firstRole {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {r : Fin 4 → ι} {S : Finset (Fin 4)} {core : Fin 4 → Prop}
    (hS : ∀ i ∈ S, core i)
    (hc : ∀ i j, Directed G r i j → core j → core i)
    {u : ι} {m : ℕ} (hu : u ∈ (addParents G)^[m] (S.image r)) :
    ∃ j, core j ∧ FirstRole G r u j := by
  induction m generalizing u with
  | zero =>
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    exact ⟨j, hS j hj, .here j⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at hu
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hu
    rcases hu with hu | ⟨v, hv, he⟩
    · exact ih hu
    · obtain ⟨j, hj, hpath⟩ := ih hv
      by_cases hu : Hidden r u
      · exact ⟨j, hj, .next hu he hpath⟩
      · simp only [Hidden, Set.mem_range, not_not] at hu
        obtain ⟨i, rfl⟩ := hu
        exact ⟨i, hc i j ⟨v, he, hpath⟩ hj, .here i⟩

private structure SepCertificate (D B : Fin 4 → Fin 4 → Prop) (x y : Fin 4)
    (Z : Finset (Fin 4)) where
  core : Fin 4 → Prop
  head : Fin 4 → Bool
  tail : Fin 4 → Bool
  endpoints : ∀ i ∈ ({x, y} : Finset (Fin 4)) ∪ Z, core i
  closed : ∀ i j, D i j → core j → core i
  vertex : ∀ i, core i → i ∉ Z → head i = tail i
  arrow : ∀ i j, D i j → core j → i ∉ Z → tail i = head j
  fork : ∀ i j, B i j → core i → core j → head i = head j
  side : tail x ≠ tail y

private theorem sepCertificate_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {r : Fin 4 → ι} (hr : Function.Injective r)
    {D B : Fin 4 → Fin 4 → Prop}
    (hD : ∀ i j, Directed G r i j → D i j)
    (hB : ∀ i j, Shared G r i j → i ≠ j → B i j)
    {x y : Fin 4} {Z : Finset (Fin 4)}
    (cert : SepCertificate D B x y Z) :
    DSep G {r x} {r y} (Z.image r) := by
  classical
  let S : Finset (Fin 4) := {x, y} ∪ Z
  have hS : S.image r = {r x} ∪ {r y} ∪ Z.image r := by
    simp [S]
  let A := ancestors G (S.image r)
  have reach (u : ι) (hu : u ∈ A) : ∃ j, cert.core j ∧ FirstRole G r u j :=
    ancestor_firstRole cert.endpoints (fun i j h => cert.closed i j (hD i j h)) hu
  let paint (u : ι) (b : Bool) : Prop :=
    ∃ j, cert.core j ∧ FirstRole G r u j ∧
      (if Hidden r u then cert.head j else cert.tail j) = b
  have paint_role {i b} (h : paint (r i) b) : cert.tail i = b := by
    obtain ⟨j, _, ht, e⟩ := h
    obtain rfl := firstRole_bound hr ht
    simpa [Hidden, Set.mem_range, show ∃ j, r j = r i from ⟨i, rfl⟩] using e
  have paint_of_role {i} (h : cert.core i) : paint (r i) (cert.tail i) := by
    refine ⟨i, h, .here i, ?_⟩
    simp [Hidden, Set.mem_range, show ∃ j, r j = r i from ⟨i, rfl⟩]
  have heads {i j} (hs : Shared G r i j) (hi : cert.core i) (hj : cert.core j) :
      cert.head i = cert.head j := by
    by_cases he : i = j
    · rw [he]
    · exact cert.fork i j (hB i j hs he) hi hj
  have incoming {u v b j} (hp : paint u b) (hu : u ∉ Z.image r)
      (he : u ∈ G v) (hj : cert.core j) (hv : FirstRole G r v j) :
      b = cert.head j := by
    obtain ⟨i, hi, ht, hpaint⟩ := hp
    by_cases h : Hidden r u
    · rw [ite_eq_left h] at hpaint
      exact hpaint.symm.trans
        (heads ⟨u, h, ht, .next h he hv⟩ hi hj)
    · have hu' : ∃ k, r k = u := by
        simpa only [Hidden, Set.mem_range, not_not] using h
      obtain ⟨k, rfl⟩ := hu'
      obtain rfl := firstRole_bound hr ht
      rw [ite_eq_right h] at hpaint
      exact hpaint.symm.trans
        (cert.arrow k j (hD k j ⟨v, he, hv⟩) hj
          (fun hZ => hu (mem_image_of_mem _ hZ)))
  have paint_head {u b j} (hp : paint u b) (hu : u ∉ Z.image r)
      (hj : cert.core j) (ht : FirstRole G r u j) : cert.head j = b := by
    obtain ⟨i, hi, hi', hpaint⟩ := hp
    by_cases h : Hidden r u
    · rw [ite_eq_left h] at hpaint
      exact (heads ⟨u, h, hi', ht⟩ hi hj).symm.trans hpaint
    · have hu' : ∃ k, r k = u := by
        simpa only [Hidden, Set.mem_range, not_not] using h
      obtain ⟨k, rfl⟩ := hu'
      obtain rfl := firstRole_bound hr ht
      obtain rfl := firstRole_bound hr hi'
      rw [ite_eq_right h] at hpaint
      exact (cert.vertex k hj (fun hZ => hu (mem_image_of_mem _ hZ))).trans hpaint
  have propagate {u v b} (hp : paint u b) (hu : u ∉ Z.image r)
      (hv : v ∉ Z.image r) (he : moralAdj G A u v) : paint v b := by
    obtain ⟨hAu, hAv, h⟩ := he
    obtain ⟨i, hi, htrace⟩ := reach v hAv
    let c : Bool := if Hidden r v then cert.head i else cert.tail i
    have cp : paint v c := ⟨i, hi, htrace, rfl⟩
    suffices c = b from this ▸ cp
    rcases h with he | he | ⟨w, hw, h₁, h₂⟩
    · obtain ⟨j, hj, ht⟩ := reach u hAu
      exact (incoming cp hv he hj ht).trans (paint_head hp hu hj ht)
    · exact (paint_head cp hv hi htrace).symm.trans (incoming hp hu he hi htrace).symm
    · obtain ⟨j, hj, ht⟩ := reach w hw
      exact (incoming cp hv h₂ hj ht).trans (incoming hp hu h₁ hj ht).symm
  have separated (i j : Fin 4) (hi : cert.core i) (hne : cert.tail i ≠ cert.tail j) :
      Disjoint ((addNeighbours G A (Z.image r))^[Fintype.card ι]
        ({r i} \ Z.image r)) ({r j} \ Z.image r) := by
    have inv {m : ℕ} {u : ι} (h : u ∈ (addNeighbours G A (Z.image r))^[m]
        ({r i} \ Z.image r)) : paint u (cert.tail i) ∧ u ∉ Z.image r := by
      induction m generalizing u with
      | zero =>
        have hu := mem_sdiff.mp h
        obtain rfl := mem_singleton.mp hu.1
        exact ⟨paint_of_role hi, hu.2⟩
      | succ m ih =>
        rw [Function.iterate_succ_apply'] at h
        simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at h
        rcases h with h | ⟨hZ, v, hv, he⟩
        · exact ih h
        · obtain ⟨hp, hn⟩ := ih hv
          exact ⟨propagate hp hn hZ he, hZ⟩
    refine disjoint_left.mpr fun u hu hj => ?_
    obtain rfl := mem_singleton.mp (mem_sdiff.mp hj).1
    exact hne (paint_role (inv hu).1).symm
  have hx := cert.endpoints x (by simp)
  have hy := cert.endpoints y (by simp)
  have hA₁ : ancestors G ({r x} ∪ {r y} ∪ Z.image r) = A := by rw [← hS]
  have hA₂ : ancestors G ({r y} ∪ {r x} ∪ Z.image r) = A := by rw [union_comm {r y}, hA₁]
  constructor
  · simpa only [DSepDir, hA₁] using separated x y hx cert.side
  · simpa only [DSepDir, hA₂] using separated y x hy cert.side.symm

private theorem projected_nonancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {r : Fin 4 → ι} (hr : Function.Injective r)
    {D : Fin 4 → Fin 4 → Prop} (hD : ∀ i j, Directed G r i j → D i j)
    {i j : Fin 4} {core : Fin 4 → Prop} (hj : core j) (hi : ¬ core i)
    (hc : ∀ i j, D i j → core j → core i) : r i ∉ ancestors G {r j} := by
  intro h
  have ht : r i ∈ (addParents G)^[Fintype.card ι] (({j} : Finset (Fin 4)).image r) := by
    simpa [ancestors] using h
  obtain ⟨k, hk, hk'⟩ := ancestor_firstRole (core := core) (fun i e => by
    obtain rfl := mem_singleton.mp e
    exact hj) (fun i j h => hc i j (hD i j h)) ht
  obtain rfl := firstRole_bound hr hk'
  exact hi hk
private theorem continuous_sum_at {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ → ℝ) (t : ℝ) (h : ∀ i ∈ S, ContinuousAt (f i) t) :
    ContinuousAt (fun e => ∑ i ∈ S, f i e) t := by
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) t)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem continuous_prod_at {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → ℝ → ℝ) (t : ℝ) (h : ∀ i ∈ S, ContinuousAt (f i) t) :
    ContinuousAt (fun e => ∏ i ∈ S, f i e) t := by
  induction S using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t)
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem continuous_list_prod_at {α : Type*} (L : List α)
    (f : α → ℝ → ℝ) (t : ℝ) (h : ∀ i ∈ L, ContinuousAt (f i) t) :
    ContinuousAt (fun e => (L.map fun i => f i e).prod) t := by
  induction L with
  | nil => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) t)
  | cons i L ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h i (by simp)).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem continuous_marg_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : ℝ → ((i : ι) → V i) → ℝ) (S : Finset ι) (x : (i : ι) → V i)
    (t : ℝ) (h : ∀ z, ContinuousAt (fun e => f e z) t) :
    ContinuousAt (fun e => marg (f e) S x) t := by
  exact continuous_sum_at _ _ t (fun z _ => h z)

private theorem continuous_eval_at {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (Q : Term ι) (f : ℝ → ((i : ι) → V i) → ℝ) (x : (i : ι) → V i)
    (t : ℝ) (h : ∀ z, ContinuousAt (fun e => f e z) t)
    (hden : ∀ z ∈ off Q.summed x, ∀ p ∈ Q.factors, marg (f t) p.2 z ≠ 0) :
    ContinuousAt (fun e => Q.eval (f e) x) t := by
  refine continuous_sum_at (off Q.summed x) _ t fun z hz => ?_
  refine continuous_list_prod_at Q.factors _ t fun p hp => ?_
  exact (continuous_marg_at f _ z t h).div (continuous_marg_at f _ z t h) (hden z hz p hp)

private abbrev Tables {n : ℕ} (card : Fin n → ℕ) :=
  (i : Fin n) → ((j : Fin n) → Fin (card j)) → Fin (card i) → ℝ

private def tableJoint {n : ℕ} {card : Fin n → ℕ} (c : Tables card)
    (x : (i : Fin n) → Fin (card i)) : ℝ :=
  ∏ i, c i x (x i)

private def tableDo {n : ℕ} {card : Fin n → ℕ} (c : Tables card)
    (T : Fin n) (x z : (i : Fin n) → Fin (card i)) : ℝ :=
  if z T = x T then ∏ i ∈ univ.erase T, c i z (z i) else 0

private noncomputable def smoothed {n : ℕ} {card : Fin n → ℕ} (c : Tables card)
    (e : ℝ) : Tables card :=
  fun i x v => (1 - e) * c i x v + e / (card i : ℝ)

private noncomputable def smoothedModel {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (c : Tables card)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → c i x = c i x')
    (hnorm : ∀ i x, ∑ v, c i x v = 1)
    (hnonneg : ∀ i x v, 0 ≤ c i x v)
    {e : ℝ} (he : 0 < e) (he' : e < 1) : Model G (fun i => Fin (card i)) where
  cpt := smoothed c e
  local_ i x x' hx := by
    funext v
    simp [smoothed, hlocal i x x' hx]
  pos i x v := by
    unfold smoothed
    have hv : 0 < (card i : ℝ) := by exact_mod_cast v.pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he'.le) (hnonneg i x v))
      (div_pos he hv)
  norm i x := by
    have hc : card i ≠ 0 := by have := (x i).isLt; omega
    have hc' : (card i : ℝ) ≠ 0 := by exact_mod_cast hc
    simp only [smoothed, sum_add_distrib, ← mul_sum, hnorm, mul_one, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hc']
    ring

private theorem valid_limit_tables {n : ℕ} {G : Graph (Fin n)} {Q : Term (Fin n)}
    {T Y : Fin n} (hv : ValidAll G Q T Y) {card : Fin n → ℕ} (c : Tables card)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → c i x = c i x')
    (hnorm : ∀ i x, ∑ v, c i x v = 1)
    (hnonneg : ∀ i x v, 0 ≤ c i x v)
    (x : (i : Fin n) → Fin (card i))
    (hden : ∀ z ∈ off Q.summed x, ∀ p ∈ Q.factors, marg (tableJoint c) p.2 z ≠ 0) :
    Q.eval (tableJoint c) x = marg (tableDo c T x) {Y} x := by
  let l (e : ℝ) := Q.eval (tableJoint (smoothed c e)) x
  let r (e : ℝ) := marg (tableDo (smoothed c e) T x) {Y} x
  have value₀ : smoothed c 0 = c := by
    funext i z v
    simp [smoothed]
  have entry (i : Fin n) (z : (i : Fin n) → Fin (card i)) (v : Fin (card i)) :
      ContinuousAt (fun e : ℝ => smoothed c e i z v) 0 := by
    unfold smoothed
    exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add
      (continuousAt_id.div_const _)
  have hl : ContinuousAt l 0 := by
    apply continuous_eval_at
    · intro z
      exact continuous_prod_at _ _ _ fun i _ => entry i z (z i)
    · simpa only [value₀] using hden
  have hr : ContinuousAt r 0 := by
    apply continuous_marg_at
    intro z
    unfold tableDo
    by_cases h : z T = x T
    · simpa only [h, ite_true] using continuous_prod_at (univ.erase T)
        (fun i e => smoothed c e i z (z i)) 0 (fun i _ => entry i z (z i))
    · simp only [h, ite_false]
      exact continuousAt_const
  let S := Set.Ioo (0 : ℝ) 1
  have heq (e : ℝ) (he : e ∈ S) : l e = r e := by
    let M := smoothedModel c hlocal hnorm hnonneg he.1 he.2
    have hd : M.doJoint {T} x = tableDo (smoothed c e) T x := by
      funext z
      simp only [Model.doJoint, mem_singleton, forall_eq, sdiff_singleton_eq_erase, tableDo]
      rfl
    have h := hv card M x
    rw [Model.effect, hd] at h
    exact h
  have hmem : (0 : ℝ) ∈ closure S := by
    rw [show S = Set.Ioo (0 : ℝ) 1 from rfl, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    simp
  have : (nhdsWithin 0 S).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have heev : l =ᶠ[nhdsWithin 0 S] r :=
    Filter.Eventually.mono self_mem_nhdsWithin heq
  have ht := tendsto_nhds_unique
    ((Filter.tendsto_congr' heev).mp hl.continuousWithinAt.tendsto)
    hr.continuousWithinAt.tendsto
  simpa only [l, r, value₀] using ht
private inductive Thread {ι : Type*} (G : Graph ι) (r : Fin 4 → ι) (s : ι) :
    ι → Prop
  | seed : Thread G r s s
  | relay {u v} : Thread G r s u → u ∈ G v → Hidden r v → Thread G r s v

private theorem thread_bound {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {s v : ι} (h : Thread G r s v) (hv : ¬ Hidden r v) : v = s := by
  cases h with
  | seed => rfl
  | relay _ _ hh => exact (hv hh).elim

private theorem thread_parent {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {s v : ι} (h : Thread G r s v) (hv : v ≠ s) :
    ∃ u, Thread G r s u ∧ u ∈ G v := by
  cases h with
  | seed => exact (hv rfl).elim
  | relay ht he _ => exact ⟨_, ht, he⟩

private theorem thread_firstRole {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {u v : ι} {j : Fin 4} (h : FirstRole G r v j) (he : u ∈ G v)
    {s : ι} (hu : Thread G r s u) :
    ∃ w, Thread G r s w ∧ w ∈ G (r j) := by
  induction h generalizing u with
  | here => exact ⟨u, hu, he⟩
  | next hHidden hEdge _ ih => exact ih hEdge (.relay hu he hHidden)

private theorem thread_of_directed {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {i j} (h : Directed G r i j) :
    ∃ w, Thread G r (r i) w ∧ w ∈ G (r j) := by
  obtain ⟨v, he, ht⟩ := h
  exact thread_firstRole ht he .seed

private theorem thread_of_shared {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {i j} (h : Shared G r i j) :
    ∃ s, Hidden r s ∧ (∃ u, Thread G r s u ∧ u ∈ G (r i)) ∧
      (∃ v, Thread G r s v ∧ v ∈ G (r j)) := by
  obtain ⟨s, hs, hi, hj⟩ := h
  have h {k : Fin 4} {v : ι} (hv : Hidden r v) (ht : FirstRole G r v k) :
      ∃ w, Thread G r v w ∧ w ∈ G (r k) := by
    cases ht with
    | here => exact (hv ⟨_, rfl⟩).elim
    | next _ he ht => exact thread_firstRole ht he .seed
  exact ⟨s, hs, h hs hi, h hs hj⟩

private structure Wiring {n m : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n)
    (H : Graph (Fin m)) (b : Fin 4 → Fin m) where
  home : Fin m → Fin n
  at_role : ∀ i, home (b i) = r i
  unique_role : ∀ i j, home j = r i → j = b i
  input : ∀ i, ∀ j ∈ H i, ∃ p, Thread G r (home j) p ∧ p ∈ G (home i)

section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
  {H : Graph (Fin m)} {b : Fin 4 → Fin m} (W : Wiring G r H b)

private noncomputable def signals (i : Fin n) : Finset (Fin m) := by
  classical
  exact univ.filter fun j => Thread G r (W.home j) i

private theorem mem_signals {i : Fin n} {j : Fin m} :
    j ∈ signals W i ↔ Thread G r (W.home j) i := by
  classical
  simp [signals]

private theorem signals_at_role (i : Fin 4) : signals W (r i) = {b i} := by
  ext j
  simp only [mem_signals, mem_singleton]
  constructor
  · intro h
    exact W.unique_role i j (thread_bound h (fun hz => hz ⟨i, rfl⟩)).symm
  · rintro rfl
    rw [← W.at_role]
    exact .seed

private noncomputable abbrev threadSpace (i : Fin n) :=
  (j : (signals W i : Type)) → Fin 2

private noncomputable instance threadSpace_finite (i : Fin n) : Fintype (threadSpace W i) := by
  classical
  unfold threadSpace
  infer_instance

private noncomputable def threadCard (i : Fin n) := Fintype.card (threadSpace W i)

private noncomputable def threadEquiv (i : Fin n) :
    threadSpace W i ≃ Fin (threadCard W i) :=
  Fintype.equivFin _

private abbrev Assign := (i : Fin n) → Fin (threadCard W i)

private noncomputable def bit (z : Assign W) (i : Fin n) (j : Fin m)
    (h : Thread G r (W.home j) i) : Fin 2 :=
  (threadEquiv W i).symm (z i) ⟨j, (mem_signals W).mpr h⟩

private noncomputable def pack (x : Fin m → Fin 2) : Assign W :=
  fun i => threadEquiv W i fun j => x j

private theorem bit_pack (x : Fin m → Fin 2) (i : Fin n) (j : Fin m)
    (h : Thread G r (W.home j) i) : bit W (pack W x) i j h = x j := by
  simp only [bit, pack, Equiv.symm_apply_apply]

private noncomputable def unpack (z : Assign W) (j : Fin m) : Fin 2 :=
  bit W z (W.home j) j .seed

private theorem unpack_pack (x : Fin m → Fin 2) : unpack W (pack W x) = x := by
  funext j
  exact bit_pack W x (W.home j) j .seed

private theorem pack_injective : Function.Injective (pack W) :=
  Function.LeftInverse.injective (unpack_pack W)

private theorem eq_role_iff (x z : Assign W) (i : Fin 4) :
    x (r i) = z (r i) ↔ unpack W x (b i) = unpack W z (b i) := by
  have hx (x : Assign W) :
      unpack W x (b i) = bit W x (r i) (b i) (by rw [← W.at_role]; exact .seed) := by
    have h (a : Fin n) (e : W.home (b i) = a) :
        unpack W x (b i) = bit W x a (b i) (e ▸ Thread.seed) := by
      subst a
      rfl
    exact h _ (W.at_role i)
  rw [hx x, hx z]
  constructor
  · intro h
    unfold bit
    rw [h]
  · intro h
    apply (threadEquiv W (r i)).symm.injective
    funext j
    have hj : j.val ∈ ({b i} : Finset (Fin m)) := (signals_at_role W i) ▸ j.property
    have he : j = ⟨b i, (mem_signals W).mpr
        (by rw [← W.at_role]; exact .seed)⟩ := Subtype.ext (mem_singleton.mp hj)
    rw [he]
    exact h

private noncomputable def readInputs (z : Assign W) (i j : Fin m) : Fin 2 :=
  if h : j ∈ H i then
    bit W z (W.input i j h).choose j (W.input i j h).choose_spec.1
  else 0

private theorem readInputs_pack (M : Model H (fun _ => Fin 2)) (x : Fin m → Fin 2)
    (i : Fin m) : M.cpt i (readInputs W (pack W x) i) = M.cpt i x := by
  apply M.local_
  intro j hj
  simp [readInputs, hj, bit_pack]

private noncomputable def slotTable (M : Model H (fun _ => Fin 2)) (z : Assign W)
    (i : Fin n) (j : (signals W i : Type)) (v : Fin 2) : ℝ :=
  if h : i = W.home j then M.cpt j (readInputs W z j) v
  else
    let pre := thread_parent ((mem_signals W).mp j.property) h
    if v = bit W z pre.choose j pre.choose_spec.1 then 1 else 0

private noncomputable def threaded (M : Model H (fun _ => Fin 2)) :
    Tables (threadCard W) :=
  fun i z v => ∏ j : (signals W i : Type), slotTable W M z i j ((threadEquiv W i).symm v j)

private theorem threaded_local (M : Model H (fun _ => Fin 2)) (i : Fin n) (x z : Assign W)
    (h : ∀ j ∈ G i, x j = z j) : threaded W M i x = threaded W M i z := by
  funext v
  apply Finset.prod_congr rfl
  intro j _
  unfold slotTable
  split_ifs with hsite
  · apply congrFun
    apply M.local_
    intro k hk
    simp only [readInputs, dite_eq_left hk, bit]
    have hw : (W.input j k hk).choose ∈ G i := by
      simpa only [hsite] using (W.input j k hk).choose_spec.2
    rw [h _ hw]
  · dsimp only
    unfold bit
    rw [h _ (thread_parent ((mem_signals W).mp j.property) hsite).choose_spec.2]

private theorem threaded_nonneg (M : Model H (fun _ => Fin 2))
    (i : Fin n) (x : Assign W) (v : Fin (threadCard W i)) : 0 ≤ threaded W M i x v := by
  apply prod_nonneg
  intro j _
  unfold slotTable
  split_ifs
  · exact (M.pos _ _ _).le
  · dsimp only
    split_ifs <;> norm_num

private theorem threaded_norm (M : Model H (fun _ => Fin 2)) (i : Fin n) (x : Assign W) :
    ∑ v, threaded W M i x v = 1 := by
  classical
  unfold threaded
  rw [← (threadEquiv W i).sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro j _
  unfold slotTable
  split_ifs with h
  · exact M.norm _ _
  · dsimp only
    rw [Finset.sum_ite_eq']
    simp

private theorem slotTable_pack (M : Model H (fun _ => Fin 2)) (x : Fin m → Fin 2)
    (i : Fin n) (j : (signals W i : Type)) :
    slotTable W M (pack W x) i j (x j) =
      if i = W.home j then M.cpt j x (x j) else 1 := by
  unfold slotTable
  by_cases h : i = W.home j <;> simp [h, bit_pack, readInputs_pack]
end

section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
  {H : Graph (Fin m)} {b : Fin 4 → Fin m} (W : Wiring G r H b)

private theorem threaded_product_pack (M : Model H (fun _ => Fin 2)) (x : Fin m → Fin 2)
    (U : Finset (Fin n)) :
    ∏ i ∈ U, threaded W M i (pack W x) (pack W x i) =
      ∏ j ∈ univ.filter (fun j => W.home j ∈ U), M.cpt j x (x j) := by
  classical
  let K : Finset (Fin m) := univ.filter (fun j => W.home j ∈ U)
  rw [← Finset.prod_fiberwise_of_maps_to (s := K) (g := W.home)
    (fun j hj => (mem_filter.mp hj).2)]
  apply prod_congr rfl
  intro i hi
  simp only [threaded, pack, Equiv.symm_apply_apply, slotTable_pack]
  rw [← Finset.prod_subtype (signals W i) (fun _ => Iff.rfl)
    (fun j => if i = W.home j then M.cpt j x (x j) else 1), ← Finset.prod_filter]
  congr 1
  ext j
  simp only [K, mem_filter, mem_signals, mem_univ, true_and]
  constructor
  · rintro ⟨_, rfl⟩
    exact ⟨hi, rfl⟩
  · rintro ⟨_, rfl⟩
    exact ⟨.seed, rfl⟩

private theorem threaded_support (hG : Acyclic G)
    (M : Model H (fun _ => Fin 2)) (U : Finset (Fin n))
    (hU : ∀ i, Hidden r i → i ∈ U) (z : Assign W)
    (hp : (∏ i ∈ U, threaded W M i z (z i)) ≠ 0) :
    pack W (unpack W z) = z := by
  obtain ⟨rank, hrank⟩ := hG
  have bits (i : Fin n) : ∀ j (h : Thread G r (W.home j) i),
      bit W z i j h = unpack W z j := by
    induction i using (measure rank).wf.induction with
    | h i ih =>
      intro j hj
      by_cases he : i = W.home j
      · subst i
        rfl
      · have hh : Hidden r i := by
          by_contra hn
          exact he (thread_bound hj hn)
        let j' : (signals W i : Type) := ⟨j, (mem_signals W).mpr hj⟩
        have nz := prod_ne_zero_iff.mp (prod_ne_zero_iff.mp hp i (hU i hh)) j' (mem_univ j')
        let p := thread_parent hj he
        have hrelay : bit W z i j hj = bit W z p.choose j p.choose_spec.1 := by
          by_contra hn
          apply nz
          change slotTable W M z i j' (bit W z i j hj) = 0
          simp [slotTable, j', he, hn]
        exact hrelay.trans (ih p.choose (hrank i _ p.choose_spec.2) j p.choose_spec.1)
  funext i
  apply (threadEquiv W i).symm.injective
  funext j
  simp only [pack, Equiv.symm_apply_apply]
  exact (bits i j ((mem_signals W).mp j.property)).symm

private theorem threaded_joint_zero (hG : Acyclic G) (M : Model H (fun _ => Fin 2))
    (z : Assign W) (hz : z ∉ Set.range (pack W)) : tableJoint (threaded W M) z = 0 := by
  by_contra h
  exact hz ⟨_, threaded_support W hG M univ (fun _ _ => mem_univ _) z h⟩

private theorem threaded_do_zero (hG : Acyclic G) (M : Model H (fun _ => Fin 2))
    (t : Fin 4) (x z : Assign W) (hz : z ∉ Set.range (pack W)) :
    tableDo (threaded W M) (r t) x z = 0 := by
  unfold tableDo
  split_ifs
  · by_contra h
    apply hz
    refine ⟨_, threaded_support W hG M _ (fun i hi => ?_) z h⟩
    exact mem_erase.mpr ⟨fun e => hi ⟨t, e.symm⟩, mem_univ _⟩
  · rfl

private theorem threaded_joint_pack (M : Model H (fun _ => Fin 2)) (x : Fin m → Fin 2) :
    tableJoint (threaded W M) (pack W x) = M.joint x := by
  simpa [tableJoint, Model.joint] using threaded_product_pack W M x univ

private theorem threaded_do_pack (M : Model H (fun _ => Fin 2))
    (t : Fin 4) (x : Assign W) (z : Fin m → Fin 2) :
    tableDo (threaded W M) (r t) x (pack W z) =
      M.doJoint {b t} (unpack W x) z := by
  have hs : univ.filter (fun j => W.home j ∈ (univ : Finset (Fin n)).erase (r t)) =
      (univ : Finset (Fin m)).erase (b t) := by
    ext j
    simp only [mem_filter, mem_univ, mem_erase, and_true, true_and]
    exact not_congr ⟨W.unique_role t j, fun h => h ▸ W.at_role t⟩
  unfold tableDo Model.doJoint
  have he : pack W z (r t) = x (r t) ↔ z (b t) = unpack W x (b t) := by
    rw [eq_role_iff W, unpack_pack]
  simp only [mem_singleton, forall_eq, sdiff_singleton_eq_erase, he, threaded_product_pack, hs]

private theorem threaded_marg (f : Assign W → ℝ) (g : (Fin m → Fin 2) → ℝ)
    (hp : ∀ x, f (pack W x) = g x)
    (hz : ∀ z, z ∉ Set.range (pack W) → f z = 0) (S : Finset (Fin 4)) (x : Assign W) :
    marg f (S.image r) x = marg g (S.image b) (unpack W x) := by
  classical
  let L : Finset (Fin m → Fin 2) :=
    univ.filter fun z => ∀ j ∈ S.image b, z j = unpack W x j
  let R : Finset (Assign W) :=
    univ.filter fun z => ∀ j ∈ S.image r, z j = x j
  have left : marg f (S.image r) x = ∑ z ∈ R, f z := by
    unfold marg
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [R, mem_filter, mem_univ, true_and]
  have right : marg g (S.image b) (unpack W x) = ∑ z ∈ L, g z := by
    unfold marg
    refine sum_congr ?_ fun _ _ => rfl
    ext z
    simp only [L, mem_filter, mem_univ, true_and]
  rw [left, right]
  have match_mem (z : Fin m → Fin 2) : pack W z ∈ R ↔ z ∈ L := by
    simp only [R, L, mem_filter, mem_univ, true_and, forall_mem_image,
      eq_role_iff W, unpack_pack]
  have sub : L.image (pack W) ⊆ R := by
    intro z h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact (match_mem u).mpr hu
  calc
    ∑ z ∈ R, f z = ∑ z ∈ L.image (pack W), f z := by
      symm
      exact sum_subset sub (fun z hz' hn => hz z (by
        rintro ⟨u, rfl⟩
        exact hn (mem_image_of_mem _ ((match_mem u).mp hz'))))
    _ = ∑ z ∈ L, g z := by
      rw [sum_image (pack_injective W).injOn]
      exact sum_congr rfl fun x _ => hp x
end

section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
  {H : Graph (Fin m)} {b : Fin 4 → Fin m} (W : Wiring G r H b)

private theorem home_mem_image {S : Finset (Fin 4)} (j : Fin m) :
    W.home j ∈ S.image r ↔ j ∈ S.image b := by
  simp only [mem_image]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i, hi, (W.unique_role i j h.symm).symm⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, hi, (W.at_role i).symm⟩

private theorem unpack_congr_site (x z : Assign W) (j : Fin m)
    (e : x (W.home j) = z (W.home j)) : unpack W x j = unpack W z j := by
  unfold unpack bit
  rw [e]

private theorem threaded_eval (Q : Term (Fin 4)) (f : Assign W → ℝ)
    (g : (Fin m → Fin 2) → ℝ) (x : Assign W)
    (h : ∀ (S : Finset (Fin 4)) z, marg f (S.image r) z = marg g (S.image b) (unpack W z)) :
    (Q.map r).eval f x = (Q.map b).eval g (unpack W x) := by
  classical
  let S := Q.summed
  let L := off (S.image r) x
  let R := off (S.image b) (unpack W x)
  let fill (w : Fin m → Fin 2) : Assign W :=
    fun i => if i ∈ S.image r then pack W w i else x i
  change ∑ z ∈ L, _ = ∑ w ∈ R, _
  refine sum_nbij' (unpack W) fill ?_ ?_ ?_ ?_ ?_
  · intro z hz
    simp only [L, R, off, mem_filter, mem_univ, true_and] at hz ⊢
    intro j hj
    apply unpack_congr_site
    exact hz _ (fun he => hj ((home_mem_image W j).mp he))
  · intro w _
    simp only [L, off, mem_filter, mem_univ, true_and]
    intro i hi
    simp only [fill, hi, ite_false]
  · intro z hz
    simp only [L, off, mem_filter, mem_univ, true_and] at hz
    funext i
    by_cases hi : i ∈ S.image r
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      simp only [fill, hi, ite_true]
      exact (eq_role_iff W _ _ j).mpr (congrFun (unpack_pack W _) _)
    · simpa only [fill, hi, ite_false] using (hz i hi).symm
  · intro w hw
    simp only [R, off, mem_filter, mem_univ, true_and] at hw
    funext i
    by_cases hi : i ∈ S.image b
    · have he := (home_mem_image W i).mpr hi
      exact (unpack_congr_site W _ _ i (by simp only [fill, he, ite_true])).trans (congrFun (unpack_pack W w) i)
    · have he : W.home i ∉ S.image r := fun he => hi ((home_mem_image W i).mp he)
      exact (unpack_congr_site W _ _ i (by simp only [fill, he, ite_false])).trans (hw _ hi).symm
  · intro z _
    simp only [Term.map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    change cond f {r p.1} (p.2.image r) z = cond g {b p.1} (p.2.image b) (unpack W z)
    unfold cond
    have ea (f : Fin 4 → Fin n) : ({f p.1} : Finset (Fin n)) ∪ p.2.image f =
        ({p.1} ∪ p.2).image f := by simp
    have eb : ({b p.1} : Finset (Fin m)) ∪ p.2.image b =
        ({p.1} ∪ p.2).image b := by simp
    rw [ea r, eb, h, h]

include W in
private theorem valid_of_wiring (hG : Acyclic G) (Q : Term (Fin 4))
    (t y : Fin 4) (hv : ValidAll G (Q.map r) (r t) (r y)) :
    Valid H (fun _ => Fin 2) (Q.map b) (b t) (b y) := by
  intro M x
  let f := tableJoint (threaded W M)
  have hm (S : Finset (Fin 4)) (z : Assign W) :
      marg f (S.image r) z = marg M.joint (S.image b) (unpack W z) :=
    threaded_marg W f M.joint (threaded_joint_pack W M) (threaded_joint_zero W hG M) S z
  have hden (z : Assign W) (_ : z ∈ off (Q.map r).summed (pack W x))
      (p : Fin n × Finset (Fin n)) (hp : p ∈ (Q.map r).factors) : marg f p.2 z ≠ 0 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    rw [show (r q.1, q.2.image r).2 = q.2.image r from rfl, hm]
    exact (marg_pos (fun z => (Finset.prod_pos fun i _ => M.pos i z (z i)).le) _
      (Finset.prod_pos fun i _ => M.pos i (unpack W z) (unpack W z i))).ne'
  have h := valid_limit_tables hv (threaded W M) (threaded_local W M)
    (threaded_norm W M) (threaded_nonneg W M) (pack W x) hden
  change (Q.map r).eval f (pack W x) = _ at h
  rw [threaded_eval W Q f M.joint _ hm] at h
  have he := threaded_marg W (tableDo (threaded W M) (r t) (pack W x))
    (M.doJoint {b t} (unpack W (pack W x)))
    (threaded_do_pack W M t (pack W x)) (threaded_do_zero W hG M t (pack W x))
    {y} (pack W x)
  rw [image_singleton, image_singleton] at he
  rw [he, unpack_pack W] at h
  exact h
end
private def roleIndex {k : ℕ} (i : Fin (4 + k)) : Fin 4 := Fin.ofNat 4 i.val

private theorem roleIndex_inv {k : ℕ} (i : Fin 4) : roleIndex (smallBinding k i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

private theorem smallBinding_inv {k : ℕ} (i : Fin (4 + k)) (hi : i.val < 4) :
    smallBinding k (roleIndex i) = i := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt hi

private def children {k : ℕ} (es : List (Fin (4 + k) × Fin (4 + k))) (i : Fin (4 + k)) :
    List (Fin 4) :=
  (es.filterMap fun p => if p.1 = i then some (roleIndex p.2) else none)

private def patternPossible {k : ℕ} (D B : Fin 4 → Fin 4 → Prop)
    (es : List (Fin (4 + k) × Fin (4 + k))) : Prop :=
  (∀ p ∈ es, p.2.val < 4 ∧ (p.1.val < 4 → D (roleIndex p.1) (roleIndex p.2))) ∧
  ∀ j : Fin (4 + k), ¬ j.val < 4 →
    match children es j with
    | [u, v] => B u v
    | _ => False

private theorem pattern_wiring {n k : ℕ} {G : Graph (Fin n)}
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (es : List (Fin (4 + k) × Fin (4 + k)))
    (h : patternPossible (Directed G r) (Shared G r) es) :
    Nonempty (Wiring G r (roleGraph es) (smallBinding k)) := by
  have path_to i (h' : ¬ (i : Fin (4 + k)).val < 4) :
      ∃ s, Hidden r s ∧ ∀ j ∈ children es i, ∃ u, Thread G r s u ∧ u ∈ G (r j) := by
    have hi := h.2 i h'
    generalize e : children es i = l at hi ⊢
    match l with
    | [a, b] =>
      obtain ⟨s, hs, ha, hb⟩ := thread_of_shared hi
      refine ⟨s, hs, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ha
      · obtain rfl := List.mem_singleton.mp hj
        exact hb
    | [] => exact False.elim hi
    | [_] => exact False.elim hi
    | _ :: _ :: _ :: _ => exact False.elim hi
  let home (i : Fin (4 + k)) :=
    if hi : i.val < 4 then r (roleIndex i) else (path_to i hi).choose
  refine ⟨⟨home, ?_, ?_, ?_⟩⟩
  · intro i
    have hi : (smallBinding k i).val < 4 := i.isLt
    simp [home, hi, roleIndex_inv]
  · intro i j hj
    by_cases h' : j.val < 4
    · have e : r (roleIndex j) = r i := by simpa only [home, dite_eq_left h'] using hj
      rw [← hr e, smallBinding_inv j h']
    · have he : (path_to j h').choose = r i := by
        simpa only [home, dite_eq_right h'] using hj
      exact ((path_to j h').choose_spec.1 ⟨i, he.symm⟩).elim
  · intro i j hj
    obtain ⟨p, hp, hpj⟩ := mem_image.mp hj
    simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at hp
    obtain rfl := hpj.symm
    obtain rfl := hp.2.symm
    obtain ⟨hi, hadd⟩ := h.1 p hp.1
    by_cases h' : p.1.val < 4
    · simpa only [home, dite_eq_left h', dite_eq_left hi] using thread_of_directed (hadd h')
    · have hchild : roleIndex p.2 ∈ children es p.1 := by
        unfold children
        exact List.mem_filterMap.mpr ⟨p, hp.1, by simp⟩
      simpa only [home, dite_eq_right h', dite_eq_left hi] using
        (path_to p.1 h').choose_spec.2 (roleIndex p.2) hchild

private theorem valid_excludes_projected_obstruction {n k : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    {es : List (Fin (4 + k) × Fin (4 + k))} (ho : Obstruction k es) :
    ¬ patternPossible (Directed G r) (Shared G r) es := by
  intro h
  obtain ⟨W⟩ := pattern_wiring r hr es h
  have he := valid_of_wiring W hG F 0 1 hv
  rw [smallBinding_zero, smallBinding_one] at he
  have hg : witnessGap es := by
    cases ho
    · exact directedGaps _ (by assumption)
    · exact oneCommonParentGaps _ (by assumption)
    · exact twoCommonParentGaps _ (by assumption)
  exact (witnessModel (roleGraph es)).not_valid (F.map (smallBinding k)) 0 1
    (fun _ => 0) hg he
private def roleList : List (Fin 4) := [0, 1, 2, 3]
private theorem mem_roleList (i : Fin 4) : i ∈ roleList := by
  have h : ∀ i : Fin 4, i ∈ roleList := by decide
  exact h i

private def closeBool {α : Type*} (L : List α) (edge : α → α → Bool)
    (init : α → Bool) (n : ℕ) : α → Bool :=
  match n with
  | 0 => init
  | n + 1 =>
    let prev := closeBool L edge init n
    fun i => prev i || L.any (fun j => prev j && edge j i)

private theorem closeBool_init {α : Type*} {L : List α} {edge : α → α → Bool}
    {init : α → Bool} (n : ℕ) {i : α} (h : init i = true) :
    closeBool L edge init n i = true := by
  induction n with
  | zero => exact h
  | succ n ih => simp [closeBool, ih]

private theorem closeBool_succ {α : Type*} {L : List α} {edge : α → α → Bool}
    {init : α → Bool} {n : ℕ} {i j : α} (hi : i ∈ L)
    (h : closeBool L edge init n i = true) (he : edge i j = true) :
    closeBool L edge init (n + 1) j = true := by
  simp only [closeBool, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
  exact Or.inr ⟨i, hi, h, he⟩

private theorem closeBool_subset {α : Type*} {L : List α} {edge : α → α → Bool}
    {init : α → Bool} {n : ℕ} {i : α} (h : closeBool L edge init n i = true) :
    closeBool L edge init (n + 1) i = true := by
  simp only [closeBool, Bool.or_eq_true]
  exact Or.inl h

private theorem closeBool_stable {α : Type*} [Fintype α] [DecidableEq α]
    (L : List α) (edge : α → α → Bool) (init : α → Bool) :
    closeBool L edge init (Fintype.card α + 1) =
      closeBool L edge init (Fintype.card α) := by
  let f n := closeBool L edge init n
  let S n := univ.filter (fun i => f n i = true)
  have step (n : ℕ) : S n ⊆ S (n + 1) := fun i hi =>
    mem_filter.mpr ⟨mem_univ i, closeBool_subset (mem_filter.mp hi).2⟩
  have fun_eq {n : ℕ} (h : S n = S (n + 1)) : f n = f (n + 1) := by
    funext i
    apply Bool.eq_iff_iff.mpr
    have e : i ∈ S n ↔ i ∈ S (n + 1) := by rw [h]
    simpa only [S, mem_filter, mem_univ, true_and] using e
  have persist {n : ℕ} (h : f n = f (n + 1)) (k : ℕ) :
      f (n + k) = f (n + k + 1) := by
    induction k with
    | zero => exact h
    | succ k ih =>
      have e (m : ℕ) : f (m + 1) =
          (fun i => f m i || L.any (fun j => f m j && edge j i)) := rfl
      change f (n + k + 1) = f (n + k + 1 + 1)
      calc
        f (n + k + 1) = _ := e (n + k)
        _ = (fun i => f (n + k + 1) i || L.any (fun j => f (n + k + 1) j && edge j i)) := by rw [ih]
        _ = f (n + k + 1 + 1) := (e (n + k + 1)).symm
  by_contra hn
  have strict (n : ℕ) (h : n ≤ Fintype.card α) : (S n).card < (S (n + 1)).card := by
    apply card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨step n, ?_⟩
    intro hEq
    exact hn (by simpa only [Nat.add_sub_of_le h] using (persist (fun_eq hEq) (Fintype.card α - n)).symm)
  have grow (k : ℕ) (hk : k ≤ Fintype.card α + 1) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hk' : k ≤ Fintype.card α := by omega
      have hh := strict k hk'
      have h₀ := ih (by omega)
      omega
  have h₁ := grow (Fintype.card α + 1) le_rfl
  have h₂ := card_le_univ (S (Fintype.card α + 1))
  omega

private theorem closeBool_closed {α : Type*} [Fintype α] [DecidableEq α]
    {L : List α} {edge : α → α → Bool} {init : α → Bool} {i j : α} {n : ℕ}
    (hn : Fintype.card α = n) (hi : i ∈ L) (h : closeBool L edge init n i = true)
    (he : edge i j = true) : closeBool L edge init n j = true := by
  subst n
  rw [← closeBool_stable]
  exact closeBool_succ hi h he

private def ancestorBool (D : Fin 4 → Fin 4 → Bool) (init : Fin 4 → Bool) :
    Fin 4 → Bool :=
  closeBool roleList (fun i j => D j i) init 4

private def certEdge (D B : Fin 4 → Fin 4 → Bool) (core Z : Fin 4 → Bool)
    (i j : Fin 4) : Bool :=
  core i && core j && (B i j || B j i || (!Z i && D i j) || (!Z j && D j i))

private theorem certEdge_symm (D B : Fin 4 → Fin 4 → Bool)
    (core Z : Fin 4 → Bool) (i j : Fin 4) :
    certEdge D B core Z i j = certEdge D B core Z j i := by
  simp [certEdge, Bool.and_comm, Bool.or_comm, Bool.or_left_comm]

private def sepBool (D B : Fin 4 → Fin 4 → Bool) (x y : Fin 4) (Z : Fin 4 → Bool) :
    Bool :=
  let core := ancestorBool D (fun i => (i == x) || (i == y) || Z i)
  let side := closeBool roleList (certEdge D B core Z) (· == x) 4
  !side y

private def sepBool_cert {D B : Fin 4 → Fin 4 → Bool} {x y : Fin 4}
    {Z : Finset (Fin 4)}
    (hSep : sepBool D B x y (fun i => decide (i ∈ Z)) = true) :
    SepCertificate (fun i j => D i j = true) (fun i j => B i j = true) x y Z := by
  let z : Fin 4 → Bool := fun i => decide (i ∈ Z)
  let c := ancestorBool D (fun i => (i == x) || (i == y) || z i)
  let e := certEdge D B c z
  let side := closeBool roleList e (· == x) 4
  have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
  have closure {u v : Fin 4} (h : e u v = true) : side u = side v := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro hu
      exact closeBool_closed hcard (mem_roleList u) hu h
    · intro hv
      exact closeBool_closed hcard (mem_roleList v) hv ((certEdge_symm D B c z v u).trans h)
  have back (i j : Fin 4) (h : D i j = true) (hj : c j = true) : c i = true :=
    closeBool_closed (edge := fun i j => D j i) hcard (mem_roleList j) hj h
  refine ⟨fun i => c i = true, side, side, ?_, back, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro i hi
    apply closeBool_init
    simp only [mem_union, mem_insert, mem_singleton] at hi
    rcases hi with (rfl | rfl) | hi <;> simp_all [z]
  · intro i j hij hj hZ
    apply closure
    simp [e, certEdge, z, hj, back i j hij hj, hZ, hij]
  · intro i j hij hi hj
    apply closure
    simp [e, certEdge, hi, hj, hij]
  · have hx : side x = true := closeBool_init _ (by simp)
    have hy : side y = false := by simpa only [sepBool, Bool.not_eq_true'] using hSep
    simp [hx, hy]

private theorem ancestorBool_nonancestor {D : Fin 4 → Fin 4 → Bool} {i j : Fin 4}
    (h : ancestorBool D (· == j) i = false) :
    ∃ core : Fin 4 → Prop, core j ∧ ¬core i ∧ (∀ u v, D u v = true → core v → core u) := by
  let c := ancestorBool D (· == j)
  refine ⟨fun i => c i = true, ?_, by simp [c, h], ?_⟩
  · exact closeBool_init _ (by simp)
  · intro u v he hv
    have hcard : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    exact closeBool_closed (L := roleList) (edge := fun u v => D v u)
      hcard (mem_roleList v) hv he
private def criterionOnProjection (D B : Fin 4 → Fin 4 → Bool) : Prop :=
  let noAncestor := ancestorBool D (· == 1) 0 = false
  let sep (i j : Fin 4) (S : Finset (Fin 4)) := sepBool D B i j (fun v => decide (v ∈ S)) = true
  let cut (i j : Fin 4) := (i != 0) && D i j
  let noBackdoor := sepBool cut B 0 1 (fun _ => false) = true
  let reduceA := sep 1 3 {2} ∨ (sep 0 3 ∅ ∧ sep 2 3 ∅)
  let reduceB := sep 1 2 {3} ∨ (sep 0 2 ∅ ∧ sep 3 2 ∅)
  (reduceA ∧ noAncestor ∧ (sep 0 2 ∅ ∨ sep 1 2 ∅)) ∨
  (reduceA ∧ noBackdoor ∧ sep 0 1 {2}) ∨
  (reduceB ∧ noAncestor ∧ (sep 0 3 ∅ ∨ sep 1 3 ∅)) ∨
  (reduceB ∧ noBackdoor ∧ sep 0 1 {3}) ∨
  (noBackdoor ∧ sep 2 3 {0} ∧ sep 0 1 {2, 3})

private theorem criterionOnProjection_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {r : Fin 4 → ι} (hr : Function.Injective r)
    {D B : Fin 4 → Fin 4 → Bool}
    (hD : ∀ i j, Directed G r i j → D i j = true)
    (hB : ∀ i j, Shared G r i j → i ≠ j → B i j = true)
    (hc : criterionOnProjection D B) : C.Holds G r := by
  have obs {i j : Fin 4} {S : Finset (Fin 4)}
      (h : sepBool D B i j (fun v => decide (v ∈ S)) = true) :
      DSep G {r i} {r j} (S.image r) :=
    sepCertificate_sound hr hD hB (sepBool_cert h)
  have nonanc (h : ancestorBool D (· == 1) 0 = false) :
      r 0 ∉ ancestors G {r 1} := by
    obtain ⟨_, h₁, h₂, h₃⟩ := ancestorBool_nonancestor h
    exact projected_nonancestor hr hD h₁ h₂ h₃
  have cutD (i j : Fin 4) (h : Directed (under G {r 0}) r i j) :
      ((i != 0) && D i j) = true := by
    obtain ⟨hn, hd⟩ := projected_under_dir h
    simp [hn, hD i j hd]
  have cutB (i j : Fin 4) (h : Shared (under G {r 0}) r i j) (hne : i ≠ j) : B i j = true :=
    hB i j (projected_under_share h) hne
  have noBack (h : sepBool (fun i j => (i != 0) && D i j) B 0 1 (fun _ => false) = true) :
      DSep (under G {r 0}) {r 0} {r 1} ∅ := by
    have hs : sepBool (fun i j => (i != 0) && D i j) B 0 1
        (fun v => decide (v ∈ (∅ : Finset (Fin 4)))) = true := by simpa using h
    have h' := sepCertificate_sound hr cutD cutB (sepBool_cert hs)
    simpa using h'
  have sep (i j : Fin 4) (S : Finset (Fin 4)) :
      sepBool D B i j (fun v => decide (v ∈ S)) = true →
        DSep G {r i} {r j} (S.image r) := obs
  have s₁ := sep 1 3 {2}
  have s₂ := sep 0 3 ∅
  have s₃ := sep 2 3 ∅
  have s₄ := sep 0 2 ∅
  have s₅ := sep 1 2 ∅
  have s₆ := sep 0 1 {2}
  have s₇ := sep 1 2 {3}
  have s₈ := sep 3 2 ∅
  have s₉ := sep 1 3 ∅
  have s₁₀ := sep 0 1 {3}
  have s₁₁ := sep 2 3 {0}
  have s₁₂ := sep 0 1 {2, 3}
  simp only [image_empty, image_insert, image_singleton] at s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ s₁₀ s₁₁ s₁₂
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  unfold criterionOnProjection at hc
  dsimp only at hc
  rcases hc with ⟨h, hn, ht | hy⟩ | ⟨h, hb, hs⟩ | ⟨h, hn, ht | hy⟩ |
    ⟨h, hb, hs⟩ | ⟨hb, h₁, h₂⟩
  · exact Or.inl ⟨h.elim (fun h => Or.inl (s₁ h)) (fun h => Or.inr ⟨s₂ h.1, s₃ h.2⟩),
      nonanc hn, Or.inl (s₄ ht)⟩
  · exact Or.inl ⟨h.elim (fun h => Or.inl (s₁ h)) (fun h => Or.inr ⟨s₂ h.1, s₃ h.2⟩),
      nonanc hn, Or.inr (s₅ hy)⟩
  · exact Or.inr (Or.inl
      ⟨h.elim (fun h => Or.inl (s₁ h)) (fun h => Or.inr ⟨s₂ h.1, s₃ h.2⟩),
        noBack hb, s₆ hs⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨h.elim (fun h => Or.inl (s₇ h)) (fun h => Or.inr ⟨s₄ h.1, s₈ h.2⟩),
        nonanc hn, Or.inl (s₂ ht)⟩))
  · exact Or.inr (Or.inr (Or.inl
      ⟨h.elim (fun h => Or.inl (s₇ h)) (fun h => Or.inr ⟨s₄ h.1, s₈ h.2⟩),
        nonanc hn, Or.inr (s₉ hy)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨h.elim (fun h => Or.inl (s₇ h)) (fun h => Or.inr ⟨s₄ h.1, s₈ h.2⟩),
        noBack hb, s₁₀ hs⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨noBack hb, s₁₁ h₁, s₁₂ h₂⟩)))
private inductive Decision where
  | atom (b : Bool)
  | branch (i : Nat) (lo hi : Decision)
  | rawAnd (a b : Decision)
  | rawNot (a : Decision)
  deriving DecidableEq

private def Decision.eval (f : Nat → Bool) : Decision → Bool
  | .atom a => a
  | .branch i lo hi => if f i then hi.eval f else lo.eval f
  | .rawAnd a b => a.eval f && b.eval f
  | .rawNot a => !(a.eval f)

private def Decision.join (i : Nat) (a b : Decision) : Decision :=
  if a = b then a else .branch i a b

private theorem decision_join_eval (f : Nat → Bool) (i : Nat) (a b : Decision) :
    (Decision.join i a b).eval f = (if f i then b.eval f else a.eval f) := by
  unfold Decision.join
  split
  · rename_i h
    simp [h]
  · rfl

private def Decision.meet : Nat → Decision → Decision → Decision
  | _, .atom a, b => if a then b else .atom false
  | _, a, .atom b => if b then a else .atom false
  | n + 1, .branch i a₀ a₁, .branch j b₀ b₁ =>
    if i < j then Decision.join i (Decision.meet n a₀ (.branch j b₀ b₁))
      (Decision.meet n a₁ (.branch j b₀ b₁))
    else if j < i then Decision.join j (Decision.meet n (.branch i a₀ a₁) b₀)
      (Decision.meet n (.branch i a₀ a₁) b₁)
    else Decision.join i (Decision.meet n a₀ b₀) (Decision.meet n a₁ b₁)
  | _, a, b => .rawAnd a b

private theorem decision_meet_eval (f : Nat → Bool) (n : Nat) (a b : Decision) :
    (Decision.meet n a b).eval f = (a.eval f && b.eval f) := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [Decision.meet, Decision.eval]
    all_goals split <;> simp_all [Decision.eval]
  | succ n ih =>
    cases a <;> cases b <;> simp [Decision.meet, Decision.eval]
    case branch.branch i a₀ a₁ j b₀ b₁ =>
      by_cases h : i < j
      · simp only [ite_eq_left h, decision_join_eval, ih, Decision.eval]
        cases f i <;> simp
      · by_cases h' : j < i
        · simp only [ite_eq_right h, ite_eq_left h', decision_join_eval, ih, Decision.eval]
          cases f j <;> simp
        · have e : j = i := by omega
          subst j
          simp only [ite_eq_right h, decision_join_eval, ih]
          cases f i <;> simp
    all_goals split <;> simp_all [Decision.eval]

private def Decision.neg : Decision → Decision
  | .atom a => .atom !a
  | .branch i a b => .branch i a.neg b.neg
  | .rawNot a => a
  | .rawAnd a b => .rawNot (.rawAnd a b)

private theorem decision_neg_eval (f : Nat → Bool) (a : Decision) :
    a.neg.eval f = !(a.eval f) := by
  induction a with
  | atom => rfl
  | branch i _ _ ih₀ ih₁ => simp only [Decision.neg, Decision.eval, ih₀, ih₁]; cases f i <;> rfl
  | rawAnd => rfl
  | rawNot => simp [Decision.neg, Decision.eval]

private structure LogicOps (α : Type) where
  c : Bool → α
  a : α → α → α
  o : α → α → α
  n : α → α

private def boolOps : LogicOps Bool := ⟨id, (· && ·), (· || ·), (!·)⟩
private def decisionOps : LogicOps Decision :=
  ⟨.atom, Decision.meet 18, fun a b => (Decision.meet 18 a.neg b.neg).neg, Decision.neg⟩

private structure Interprets {α : Type} (ops : LogicOps α) (f : α → Bool) : Prop where
  c : ∀ a, f (ops.c a) = a
  a : ∀ a b, f (ops.a a b) = (f a && f b)
  o : ∀ a b, f (ops.o a b) = (f a || f b)
  n : ∀ a, f (ops.n a) = !(f a)

private theorem decision_interprets (f : Nat → Bool) : Interprets decisionOps (Decision.eval f) :=
  ⟨fun _ => rfl, decision_meet_eval f _, fun a b => by
    simp [decisionOps, decision_meet_eval, decision_neg_eval, Bool.not_and],
    decision_neg_eval f⟩

private def bigOr {α : Type} (g : LogicOps α) {ι : Type} (L : List ι) (f : ι → α) : α :=
  L.foldr (fun i b => g.o (f i) b) (g.c false)

private def bigAnd {α : Type} (g : LogicOps α) {ι : Type} (L : List ι) (f : ι → α) : α :=
  L.foldr (fun i b => g.a (f i) b) (g.c true)

private theorem bigOr_eval {α : Type} {g : LogicOps α} {f : α → Bool} (h : Interprets g f)
    {ι : Type} (L : List ι) (v : ι → α) : f (bigOr g L v) = L.any (fun i => f (v i)) := by
  induction L with
  | nil => exact h.c _
  | cons i L ih => simp only [bigOr, List.foldr_cons, List.any_cons, h.o]; rw [← ih]; rfl

private theorem bigAnd_eval {α : Type} {g : LogicOps α} {f : α → Bool} (h : Interprets g f)
    {ι : Type} (L : List ι) (v : ι → α) : f (bigAnd g L v) = L.all (fun i => f (v i)) := by
  induction L with
  | nil => exact h.c _
  | cons i L ih => simp only [bigAnd, List.foldr_cons, List.all_cons, h.a]; rw [← ih]; rfl

private def BoundedWalk {ι : Type} (edge : ι → ι → Bool) :
    ℕ → ι → ι → Prop
  | 0, i, j => i = j
  | n + 1, i, j => ∃ k, BoundedWalk edge n i k ∧ (k = j ∨ edge k j = true)

private theorem closeBool_walk {ι : Type} (L : List ι) (hL : ∀ i, i ∈ L)
    (edge : ι → ι → Bool) (init : ι → Bool) (n : ℕ) (j : ι) :
    closeBool L edge init n j = true ↔ ∃ i, init i = true ∧ BoundedWalk edge n i j := by
  induction n generalizing j with
  | zero => simp [closeBool, BoundedWalk]
  | succ n ih =>
    simp only [closeBool, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, ih, BoundedWalk]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨k, _, ⟨i, hi, hik⟩, hkj⟩)
      · exact ⟨i, hi, j, he, Or.inl rfl⟩
      · exact ⟨i, hi, k, hik, Or.inr hkj⟩
    · rintro ⟨i, hi, k, hik, rfl | hkj⟩
      · exact Or.inl ⟨i, hi, hik⟩
      · exact Or.inr ⟨k, hL k, ⟨i, hi, hik⟩, hkj⟩

private def shortRoutes (i j : Fin 4) : List (List (Fin 4 × Fin 4)) :=
  if i = j then [[]] else
    let middle := roleList.filter (fun k => k != i && k != j)
    [[(i,j)]] ++ middle.flatMap fun k =>
      [[(i,k), (k,j)]] ++ (middle.filter (· != k)).map fun l => [(i,k), (k,l), (l,j)]

private def walked (i a b c j : Fin 4) : List (Fin 4 × Fin 4) :=
  [(i,a), (a,b), (b,c), (c,j)].filter fun p => p.1 != p.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem shorten_walk :
    ∀ i a b c j : Fin 4, (shortRoutes i j).any
      (fun ps => ps.all (fun p => (walked i a b c j).contains p)) = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
private theorem extend_walk :
    ∀ i j : Fin 4, (shortRoutes i j).all (fun ps =>
      roleList.any (fun a => roleList.any (fun b => roleList.any (fun c =>
        (walked i a b c j).all (fun p => ps.contains p))))) = true := by decide +kernel

private theorem walked_consistent (edge : Fin 4 → Fin 4 → Bool) (i a b c j : Fin 4) :
    (∀ p ∈ walked i a b c j, edge p.1 p.2 = true) ↔
      (i = a ∨ edge i a = true) ∧ (a = b ∨ edge a b = true) ∧
      (b = c ∨ edge b c = true) ∧ (c = j ∨ edge c j = true) := by
  have bne {u v : Fin 4} : (u != v) = true ↔ u ≠ v := by
    by_cases h : u = v <;> simp [h]
  simp only [walked, List.mem_filter, bne, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases he : i = a
      · exact Or.inl he
      · exact Or.inr (h (i,a) ⟨Or.inl rfl, he⟩)
    · by_cases he : a = b
      · exact Or.inl he
      · exact Or.inr (h (a,b) ⟨Or.inr (Or.inl rfl), he⟩)
    · by_cases he : b = c
      · exact Or.inl he
      · exact Or.inr (h (b,c) ⟨Or.inr (Or.inr (Or.inl rfl)), he⟩)
    · by_cases he : c = j
      · exact Or.inl he
      · exact Or.inr (h (c,j) ⟨Or.inr (Or.inr (Or.inr rfl)), he⟩)
  · rintro ⟨h₁, h₂, h₃, h₄⟩ p ⟨rfl | rfl | rfl | rfl, hn⟩
    · exact h₁.resolve_left hn
    · exact h₂.resolve_left hn
    · exact h₃.resolve_left hn
    · exact h₄.resolve_left hn

private theorem walks_length_four (edge : Fin 4 → Fin 4 → Bool) (i j : Fin 4) :
    BoundedWalk edge 4 i j ↔
      ∃ a b c, ∀ p ∈ walked i a b c j, edge p.1 p.2 = true := by
  simp only [walked_consistent]
  constructor
  · rintro ⟨c, ⟨b, ⟨a, ⟨x, rfl, h₁⟩, h₂⟩, h₃⟩, h₄⟩
    exact ⟨a, b, c, h₁, h₂, h₃, h₄⟩
  · rintro ⟨a, b, c, h₁, h₂, h₃, h₄⟩
    exact ⟨c, ⟨b, ⟨a, ⟨i, rfl, h₁⟩, h₂⟩, h₃⟩, h₄⟩

private def pathCircuit {α : Type} (g : LogicOps α)
    (edge : Fin 4 → Fin 4 → α) (i j : Fin 4) : α :=
  bigOr g (shortRoutes i j) fun ps => bigAnd g ps fun p => edge p.1 p.2

private theorem pathCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (edge : Fin 4 → Fin 4 → α) (i j : Fin 4) :
    f (pathCircuit g edge i j) = true ↔ BoundedWalk (fun u v => f (edge u v)) 4 i j := by
  simp only [pathCircuit, bigOr_eval h, bigAnd_eval h, List.any_eq_true, List.all_eq_true, walks_length_four]
  constructor
  · rintro ⟨ps, hs, hp⟩
    have he := List.all_eq_true.mp (extend_walk i j) ps hs
    simp only [List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at he
    obtain ⟨a, _, b, _, c, _, hc⟩ := he
    exact ⟨a,b,c, fun p hp' => hp p (hc p hp')⟩
  · rintro ⟨a,b,c, hw⟩
    have hs := shorten_walk i a b c j
    simp only [List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at hs
    obtain ⟨ps, hs, he⟩ := hs
    exact ⟨ps, hs, fun p hp => hw p (he p hp)⟩

private def closeCircuit {α : Type} (g : LogicOps α)
    (edge : Fin 4 → Fin 4 → α) (init : Fin 4 → α) (i : Fin 4) : α :=
  bigOr g roleList fun j => g.a (init j) (pathCircuit g edge j i)

private theorem closeCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool} (h : Interprets g f)
    (edge : Fin 4 → Fin 4 → α) (init : Fin 4 → α) (i : Fin 4) :
    f (closeCircuit g edge init i) =
      closeBool roleList (fun u v => f (edge u v)) (fun u => f (init u)) 4 i := by
  apply Bool.eq_iff_iff.mpr
  rw [closeBool_walk roleList mem_roleList]
  simp only [closeCircuit, bigOr_eval h, List.any_eq_true, h.a, Bool.and_eq_true,
    pathCircuit_eval h, mem_roleList, true_and]

private def ancCircuit {α : Type} (g : LogicOps α) (D : Fin 4 → Fin 4 → α)
    (init : Fin 4 → α) : Fin 4 → α :=
  closeCircuit g (fun i j => D j i) init

private theorem ancCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D : Fin 4 → Fin 4 → α) (init : Fin 4 → α) (i : Fin 4) :
    f (ancCircuit g D init i) = ancestorBool (fun i j => f (D i j)) (fun i => f (init i)) i :=
  closeCircuit_eval h _ _ _

private def edgeCircuit {α : Type} (g : LogicOps α) (D B : Fin 4 → Fin 4 → α)
    (core : Fin 4 → α) (Z : Fin 4 → Bool) (i j : Fin 4) : α :=
  g.a (g.a (core i) (core j))
    (g.o (g.o (g.o (B i j) (B j i)) (g.a (g.c (!Z i)) (D i j))) (g.a (g.c (!Z j)) (D j i)))

private theorem edgeCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D B : Fin 4 → Fin 4 → α) (core : Fin 4 → α) (Z : Fin 4 → Bool)
    (i j : Fin 4) :
    f (edgeCircuit g D B core Z i j) =
      certEdge (fun i j => f (D i j)) (fun i j => f (B i j)) (fun i => f (core i)) Z i j := by
  simp only [edgeCircuit, certEdge, h.a, h.o, h.c]

private def sepCircuit {α : Type} (g : LogicOps α) (D B : Fin 4 → Fin 4 → α)
    (x y : Fin 4) (Z : Fin 4 → Bool) : α :=
  let core := ancCircuit g D (fun i => g.c ((i == x) || (i == y) || Z i))
  g.n (closeCircuit g (edgeCircuit g D B core Z)
    (fun u => g.c (u == x)) y)

private theorem sepCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D B : Fin 4 → Fin 4 → α) (x y : Fin 4) (Z : Fin 4 → Bool) :
    f (sepCircuit g D B x y Z) =
      sepBool (fun i j => f (D i j)) (fun i j => f (B i j)) x y Z := by
  simp only [sepCircuit, sepBool, h.n, closeCircuit_eval h,
    edgeCircuit_eval h, ancCircuit_eval h, h.c]
private def criterionCircuit {α : Type} (g : LogicOps α) (D B : Fin 4 → Fin 4 → α) : α :=
  let noAncestor := g.n (ancCircuit g D (fun i => g.c (i == 1)) 0)
  let sep (i j : Fin 4) (S : Finset (Fin 4)) := sepCircuit g D B i j (fun v => decide (v ∈ S))
  let cut (i j : Fin 4) := if i = 0 then g.c false else D i j
  let noBackdoor := sepCircuit g cut B 0 1 (fun _ => false)
  let a := g.o (sep 1 3 {2}) (g.a (sep 0 3 ∅) (sep 2 3 ∅))
  let b := g.o (sep 1 2 {3}) (g.a (sep 0 2 ∅) (sep 3 2 ∅))
  g.o (g.a a (g.a noAncestor (g.o (sep 0 2 ∅) (sep 1 2 ∅))))
    (g.o (g.a a (g.a noBackdoor (sep 0 1 {2})))
      (g.o (g.a b (g.a noAncestor (g.o (sep 0 3 ∅) (sep 1 3 ∅))))
        (g.o (g.a b (g.a noBackdoor (sep 0 1 {3})))
          (g.a noBackdoor (g.a (sep 2 3 {0}) (sep 0 1 {2, 3}))))))

private theorem criterionCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D B : Fin 4 → Fin 4 → α) :
    f (criterionCircuit g D B) = true ↔
      criterionOnProjection (fun i j => f (D i j)) (fun i j => f (B i j)) := by
  have cut (i j : Fin 4) :
      f (if i = 0 then g.c false else D i j) = ((i != 0) && f (D i j)) := by
    by_cases hi : i = 0 <;> simp [hi, h.c]
  simp only [criterionCircuit, criterionOnProjection, h.a, h.o, h.n, h.c, ancCircuit_eval h,
    sepCircuit_eval h, cut, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']

private def patternCircuit {α : Type} (g : LogicOps α) (D B : Fin 4 → Fin 4 → α)
    {k : ℕ} (es : List (Fin (4 + k) × Fin (4 + k))) : α :=
  g.a (bigAnd g es fun p => g.a (g.c (decide (p.2.val < 4)))
      (if p.1.val < 4 then D (roleIndex p.1) (roleIndex p.2) else g.c true))
    (bigAnd g (List.ofFn (n := 4 + k) id) fun j =>
      if j.val < 4 then g.c true else
        match children es j with
        | [u,v] => B u v
        | _ => g.c false)

private theorem patternCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D B : Fin 4 → Fin 4 → α) {k : ℕ}
    (es : List (Fin (4 + k) × Fin (4 + k))) :
    f (patternCircuit g D B es) = true ↔
      patternPossible (fun i j => f (D i j) = true) (fun i j => f (B i j) = true) es := by
  simp only [patternCircuit, patternPossible, h.a, h.c, bigAnd_eval h, Bool.and_eq_true,
    List.all_eq_true, decide_eq_true_eq, List.mem_ofFn, id_eq, exists_eq, true_implies]
  apply and_congr
  · apply forall_congr'
    intro p
    apply forall_congr'
    intro _
    by_cases hp : p.1.val < 4 <;> simp [hp, h.c]
  · apply forall_congr'
    intro i
    by_cases hi : i.val < 4
    · simp [hi, h.c]
    · simp only [ite_eq_right hi]
      cases children es i with
      | nil => simp [h.c, hi]
      | cons u us =>
        cases us with
        | nil => simp [h.c, hi]
        | cons v vs => cases vs <;> simp [h.c, hi]

private def noPatternsCircuit {α : Type} (g : LogicOps α) (D B : Fin 4 → Fin 4 → α)
    {k : ℕ} (L : List (List (Fin (4 + k) × Fin (4 + k)))) : α :=
  bigAnd g (L ++ L.map (swapped (k := k))) fun es => g.n (patternCircuit g D B es)

private theorem noPatternsCircuit_eval {α : Type} {g : LogicOps α} {f : α → Bool}
    (h : Interprets g f) (D B : Fin 4 → Fin 4 → α) {k : ℕ}
    (L : List (List (Fin (4 + k) × Fin (4 + k)))) :
    f (noPatternsCircuit g D B L) = true ↔
      ∀ es ∈ L ++ L.map (swapped (k := k)),
        ¬ patternPossible (fun i j => f (D i j) = true) (fun i j => f (B i j) = true) es := by
  simp only [noPatternsCircuit, bigAnd_eval h, List.all_eq_true, h.n, Bool.not_eq_true',
    ← Bool.not_eq_true, patternCircuit_eval h]

private def dIndex (i j : Fin 4) : Nat := 4 * i.val + j.val
private def bIndex (i j : Fin 4) : Nat := 16 + 4 * (min i.val j.val) + max i.val j.val
private def dSymbol (i j : Fin 4) : Decision :=
  if i = j then .atom false else .branch (dIndex i j) (.atom false) (.atom true)
private def bSymbol (i j : Fin 4) : Decision :=
  if i = j then .atom false else .branch (bIndex i j) (.atom false) (.atom true)

private def refutationCircuit : Decision :=
  let g := decisionOps
  let D := dSymbol
  let B := bSymbol
  g.a (g.n (criterionCircuit g D B))
    (g.a (noPatternsCircuit g D B (k := 0) directedEdges)
      (g.a (noPatternsCircuit g D B (k := 1) oneCommonParentEdges)
        (noPatternsCircuit g D B (k := 2) twoCommonParentEdges)))

/- Reduce the projected implication symbolically on the edge atoms.
   Each separation uses paths on its four roles. The ambient graph is arbitrary. -/
set_option maxRecDepth 40000 in
set_option maxHeartbeats 30000000 in
private theorem refutation_closed : refutationCircuit = .atom false := by
  unfold refutationCircuit
  dsimp only
  conv in (criterionCircuit _ _ _) =>
    unfold criterionCircuit
    dsimp only
    pattern (occs := *) (sepCircuit _ _ _ _ _ _)
    all_goals cbv
  conv in (noPatternsCircuit _ _ _ _) => cbv
  conv in (noPatternsCircuit _ _ _ _) => cbv
  conv in (noPatternsCircuit _ _ _ _) => cbv
  cbv

private def naturalRole (i : Nat) : Fin 4 := Fin.ofNat 4 i

private theorem index_left (i j : Fin 4) : naturalRole (dIndex i j / 4) = i := by
  apply Fin.ext
  change ((4 * i.val + j.val) / 4) % 4 = i.val
  have := i.isLt
  have := j.isLt
  omega

private theorem index_right (i j : Fin 4) : naturalRole (dIndex i j) = j := by
  apply Fin.ext
  change (4 * i.val + j.val) % 4 = j.val
  have := j.isLt
  omega

private noncomputable def actualEdges {ι : Type*} (G : Graph ι) (r : Fin 4 → ι) (p : Nat) : Bool := by
  classical
  exact if p < 16 then
    decide (Directed G r (naturalRole (p / 4)) (naturalRole p))
  else
    decide (Shared G r (naturalRole ((p - 16) / 4)) (naturalRole (p - 16)))

private theorem dIndex_lt (i j : Fin 4) : dIndex i j < 16 := by
  unfold dIndex
  have := i.isLt
  have := j.isLt
  omega

private theorem dSymbol_eval {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {i j : Fin 4} (h : i ≠ j) :
    (dSymbol i j).eval (actualEdges G r) = true ↔ Directed G r i j := by
  have eq : (dSymbol i j).eval (actualEdges G r) = actualEdges G r (dIndex i j) := by
    simp [dSymbol, h, Decision.eval]
  rw [eq]
  simp [actualEdges, dIndex_lt, index_left, index_right]

private theorem bSymbol_eval {ι : Type*} {G : Graph ι} {r : Fin 4 → ι}
    {i j : Fin 4} (h : i ≠ j) :
    (bSymbol i j).eval (actualEdges G r) = true ↔ Shared G r i j := by
  have aux (v w : Fin 4) :
      actualEdges G r (16 + dIndex v w) = true ↔ Shared G r v w := by
    have hn : ¬16 + dIndex v w < 16 := by omega
    simp [actualEdges, hn, index_left, index_right]
  have test : (bSymbol i j).eval (actualEdges G r) = actualEdges G r (bIndex i j) := by
    simp [bSymbol, h, Decision.eval]
  rw [test]
  by_cases he : i.val ≤ j.val
  · simpa [bIndex, Nat.min_eq_left he, Nat.max_eq_right he, dIndex, Nat.add_assoc] using aux i j
  · have he' : j.val ≤ i.val := by omega
    have sym : Shared G r j i ↔ Shared G r i j :=
      ⟨fun ⟨u, a, b, c⟩ => ⟨u, a, c, b⟩, fun ⟨u, a, b, c⟩ => ⟨u, a, c, b⟩⟩
    simpa [bIndex, Nat.min_eq_right he', Nat.max_eq_left he', dIndex, Nat.add_assoc] using
      (aux j i).trans sym

private theorem patternPossible_mono {k : ℕ} (D D' B B' : Fin 4 → Fin 4 → Prop)
    (d : ∀ i j, D i j → D' i j) (b : ∀ i j, B i j → B' i j)
    (es : List (Fin (4 + k) × Fin (4 + k))) (h : patternPossible D B es) :
    patternPossible D' B' es := by
  refine ⟨fun p hp => ⟨(h.1 p hp).1, fun hlt => d _ _ ((h.1 p hp).2 hlt)⟩, ?_⟩
  intro j hj
  have h' := h.2 j hj
  generalize e : children es j = l at h' ⊢
  match l with
  | [u, v] => exact b u v h'
  | [] => exact h'
  | [_] => exact h'
  | _ :: _ :: _ :: _ => exact h'

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  let env := actualEdges G r
  let d (i j : Fin 4) := (dSymbol i j).eval env
  let b (i j : Fin 4) := (bSymbol i j).eval env
  have de (i j : Fin 4) (h : d i j = true) : Directed G r i j := by
    by_cases he : i = j
    · simp [d, dSymbol, he, Decision.eval] at h
    · exact (dSymbol_eval he).mp h
  have be (i j : Fin 4) (h : b i j = true) : Shared G r i j := by
    by_cases he : i = j
    · simp [b, bSymbol, he, Decision.eval] at h
    · exact (bSymbol_eval he).mp h
  obtain ⟨rank, hRank⟩ := hG
  have hDir (i j : Fin 4) (h : Directed G r i j) : d i j = true := by
    apply (dSymbol_eval ?_).mpr h
    intro he
    have hlt := projected_rank hRank h
    rw [he] at hlt
    exact (lt_irrefl _ hlt)
  have hShare (i j : Fin 4) (h : Shared G r i j) (he : i ≠ j) : b i j = true :=
    (bSymbol_eval he).mpr h
  have excludes {k : ℕ} {es : List (Fin (4 + k) × Fin (4 + k))} (h : Obstruction k es) :
      ¬ patternPossible (fun i j => d i j = true) (fun i j => b i j = true) es :=
    fun hp => valid_excludes_projected_obstruction ⟨rank, hRank⟩ r hr hv h
      (patternPossible_mono _ _ _ _ de be es hp)
  have interp := decision_interprets env
  have h₀ := (noPatternsCircuit_eval interp dSymbol bSymbol (k := 0) directedEdges).mpr
    (fun _ h => excludes (.directed h))
  have h₁ := (noPatternsCircuit_eval interp dSymbol bSymbol (k := 1) oneCommonParentEdges).mpr
    (fun _ h => excludes (.oneCommonParent h))
  have h₂ := (noPatternsCircuit_eval interp dSymbol bSymbol (k := 2) twoCommonParentEdges).mpr
    (fun _ h => excludes (.twoCommonParents h))
  apply criterionOnProjection_sound hr hDir hShare
  apply (criterionCircuit_eval interp dSymbol bSymbol).mp
  have hclosed : refutationCircuit.eval env = false := by rw [refutation_closed]; rfl
  have hs : refutationCircuit.eval env = !(Decision.eval env (criterionCircuit decisionOps dSymbol bSymbol)) := by
    simp only [refutationCircuit, interp.a, interp.n, h₀, h₁, h₂, Bool.and_true]
  rw [hs] at hclosed
  simpa using hclosed

end IdTheory.Discovered.Shape09

example : IdTheory.Necessary IdTheory.Discovered.Shape09.F IdTheory.Discovered.Shape09.C :=
  IdTheory.Discovered.Shape09.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape09.F IdTheory.Discovered.Shape09.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape09.necessary

#print axioms IdTheory.Discovered.Shape09.necessary
