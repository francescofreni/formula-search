import IdTheory.DoCalculus
import PearlDoCalculus.Computable.DSep
import PearlDoCalculus.DoCalc.Rules

open PearlDoCalculus DAG BayesBall DoCalculus Finset
namespace IdTheory.Bridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V} {D : DAG V}

def Same (G : Graph V) (D : DAG V) := ∀ i j, j ∈ G i ↔ D.edge j i

lemma Same.cut (e : Same G D) (X : Finset V) : Same (bar G X) (cutIn D X) := by
  intro i j
  by_cases hi : i ∈ X <;> simp [bar, cutIn, hi, e i j]

lemma Same.out (e : Same G D) (X : Finset V) : Same (under G X) (cutOut D X) := by
  intro i j
  simp [under, cutOut, e i j]

lemma Same.anc (e : Same G D) (S : Finset V) : ancestors G S = Computable.ancSet D S := by
  have h : addParents G = Computable.reachStep (fun a b => D.edge b a) := by
    funext A
    ext j
    simp [addParents, Computable.reachStep, e _ _]
  unfold ancestors
  rw [h]
  rfl

lemma Same.z2 (e : Same G D) (Z W : Finset V) :
    Z \ ancestors G W = Rule3.Z2 D Z W := by
  rw [e.anc]
  ext i
  simp [Rule3.Z2, Computable.mem_ancSet, PearlDoCalculus.mem_ancestors_iff]

/-- An open Bayes-ball run induces reachability in the ancestral moral graph.
For a ball entering from a parent, remember that parent: at a conditioned
collider the next move uses the moral edge between the two parents. -/
theorem Same.sep (e : Same G D) {X Y Z : Finset V} (dx : Disjoint X Z)
    (dy : Disjoint Y Z) (sep : DSep G X Y Z) : SetSound.DSeparatedSet D Z X Y := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card V] (X \ Z)
  have seed : X ∪ Y ∪ Z ⊆ A := by
    unfold A
    rw [e.anc]
    exact Computable.subset_reachSet _ _
  have up {i j} (hi : i ∈ A) (h : D.edge j i) : j ∈ A := by
    unfold A at *
    rw [e.anc] at hi ⊢
    exact Computable.reachSet_closed (fun a b => D.edge b a) _ hi h
  have step {i j} (hi : i ∈ R) (hj : j ∉ Z) (h : moralAdj G A i j) : j ∈ R := by
    have fix : addNeighbours G A Z R = R :=
      IdAlgo.iter_fix univ (addNeighbours G A Z) (fun _ => subset_union_left)
        (fun _ _ => subset_univ _) _ (subset_univ _)
    rw [← fix]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, h⟩)
  let inv := fun s : BallState V =>
    match s.dir with
    | .fromChild => s.node ∈ A ∧ (s.node ∉ Z → s.node ∈ R)
    | .fromParent => s.node ∈ A → ∃ p ∈ R, p ∈ A ∧ D.edge p s.node
  have get {s} (hs : inv s) (ha : s.node ∈ A) (hz : s.node ∉ Z) : s.node ∈ R := by
    rcases s with ⟨v, d⟩
    cases d
    · exact hs.2 hz
    · obtain ⟨p, hp, pa, pe⟩ := hs ha
      exact step hp hz ⟨pa, ha, Or.inr (Or.inl ((e _ _).mpr pe))⟩
  have move {s t} (hs : inv s) (h : bbNext D Z (Computable.ancSet D Z) s t) : inv t := by
    have down (hz : s.node ∉ Z) (edge : D.edge s.node t.node) (d : t.dir = .fromParent) :
        inv t := by
      simp only [inv, d]
      intro ht
      exact ⟨s.node, get hs (up ht edge) hz, up ht edge, edge⟩
    unfold bbNext at h
    split at h
    · rename_i hd
      rcases h with ⟨hz, ⟨edge, dir⟩ | ⟨edge, dir⟩⟩
      · simp only [inv, hd] at hs
        simp only [inv, dir]
        exact ⟨up hs.1 edge, fun ht => step (hs.2 hz) ht
          ⟨hs.1, up hs.1 edge, Or.inl ((e _ _).mpr edge)⟩⟩
      · exact down hz edge dir
    · rename_i hd
      rcases h with ⟨hz, edge, dir⟩ | ⟨hz, edge, dir⟩
      · exact down hz edge dir
      have ha : s.node ∈ A := by
        obtain ⟨z, hz, path⟩ := (Computable.mem_ancSet _ _ _).mp hz
        unfold A
        rw [e.anc, Computable.mem_ancSet]
        exact ⟨z, mem_union_right _ hz, path⟩
      simp only [inv, hd] at hs
      obtain ⟨p, hp, pa, pe⟩ := hs ha
      simp only [inv, dir]
      exact ⟨up ha edge, fun ht => step hp ht ⟨pa, up ha edge,
        Or.inr (Or.inr ⟨_, ha, (e _ _).mpr pe, (e _ _).mpr edge⟩)⟩⟩
  intro x hx y hy
  have xn := disjoint_left.mp dx hx
  have yn := disjoint_left.mp dy hy
  apply DAG.dsepPath_iff_dsep.mpr
  apply Computable.dSeparated_of_not_bbReachable D Z xn
  intro d run
  rw [Computable.bbReachable_iff] at run
  have reach {t} (path : Relation.ReflTransGen (bbNext D Z (Computable.ancSet D Z))
      ⟨x, .fromChild⟩ t) : inv t := by
    induction path with
    | refl =>
      refine ⟨seed (mem_union_left _ (mem_union_left _ hx)), fun _ => ?_⟩
      exact (Function.id_le_iterate_of_id_le (f := addNeighbours G A Z)
        (fun _ => subset_union_left) (Fintype.card V) (X \ Z) : X \ Z ⊆ R)
        (mem_sdiff.mpr ⟨hx, xn⟩)
    | tail _ h ih => exact move ih h
  exact disjoint_left.mp (show Disjoint R (Y \ Z) from sep.1)
    (get (reach run) (seed (mem_union_left _ (mem_union_right _ hy))) yn)
    (mem_sdiff.mpr ⟨hy, yn⟩)

end IdTheory.Bridge
