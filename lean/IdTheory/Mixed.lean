import IdTheory.Criterion

/-!
# ADMGs

An acyclic directed mixed graph (ADMG) has directed edges and bidirected
edges; a bidirected edge `i ↔ j` stands for a hidden common cause of `i`
and `j`. Its causal models are those of its *hidden-variable DAG*, which
adds one hidden parent for every maximal set of at least two nodes that are
pairwise joined by bidirected edges. Every DAG with hidden variables whose
latent projection is the ADMG has the same observational and
interventional laws over the observed nodes as some model of this DAG
(Appendix A of the paper), so validity on the ADMG is validity on it.

The hidden-variable DAG of an ADMG on `Fin n` is a graph on
`Fin (n + 2 ^ n)`: node `i < n` is observed, and node `n + s` is the hidden
variable of the set whose bit mask is `s`. It is a parent of every member
when that set is a maximal bidirected clique of at least two nodes, and has
no edges otherwise; such isolated variables are independent of all others
and change no law over the observed nodes.

A criterion holds on an ADMG when it holds on its hidden-variable DAG with
the roles on observed nodes; its d-separations among observed nodes are
then m-separations in the ADMG. Since `Sufficient` and `Necessary` quantify
over every DAG of any size, they give the same statements for every ADMG
(`Sufficient.mixed`, `Necessary.mixed`).
-/

open Finset

namespace IdTheory

noncomputable section

/-- An ADMG on `Fin n`: the parent sets of the directed edges, and the
sibling sets of the bidirected edges, which are symmetric and irreflexive. -/
structure MixedGraph (n : ℕ) where
  pa : Graph (Fin n)
  bi : Fin n → Finset (Fin n)
  symm : ∀ i j, j ∈ bi i → i ∈ bi j
  irrefl : ∀ i, i ∉ bi i

namespace MixedGraph

variable {n : ℕ}

/-- The set of nodes with bit mask `s`. -/
def code (s : ℕ) : Finset (Fin n) := univ.filter fun i => s.testBit i.val

/-- `C` is a maximal set of at least two nodes pairwise joined by
bidirected edges. -/
def MaxClique (G : MixedGraph n) (C : Finset (Fin n)) : Prop :=
  2 ≤ C.card ∧ (∀ i ∈ C, ∀ j ∈ C, i ≠ j → j ∈ G.bi i) ∧
    ∀ k, k ∉ C → ∃ i ∈ C, k ∉ G.bi i

instance (G : MixedGraph n) (C : Finset (Fin n)) : Decidable (G.MaxClique C) := by
  unfold MaxClique; infer_instance

/-- The directed part is acyclic. -/
def Acyclic (G : MixedGraph n) : Prop := IdTheory.Acyclic G.pa

/-- The hidden-variable DAG. -/
def hidden (G : MixedGraph n) : Graph (Fin (n + 2 ^ n)) := fun v =>
  if h : v.val < n then
    (G.pa ⟨v.val, h⟩).image (Fin.castAdd (2 ^ n)) ∪
      univ.filter fun u : Fin (n + 2 ^ n) =>
        n ≤ u.val ∧ G.MaxClique (code (u.val - n)) ∧ (u.val - n).testBit v.val
  else ∅

/-- The rank that orders the hidden-variable DAG: hidden variables first,
then the observed nodes by a rank of the directed part. -/
def rank (r : Fin n → ℕ) (v : Fin (n + 2 ^ n)) : ℕ :=
  if h : v.val < n then r ⟨v.val, h⟩ + 1 else 0

theorem rank_castAdd (r : Fin n → ℕ) (j : Fin n) :
    rank r (Fin.castAdd (2 ^ n) j) = r j + 1 := by
  simp [rank, j.isLt]

theorem rank_of_le (r : Fin n → ℕ) {u : Fin (n + 2 ^ n)} (h : n ≤ u.val) :
    rank r u = 0 := by
  simp [rank, Nat.not_lt.mpr h]

theorem rank_of_lt (r : Fin n → ℕ) {v : Fin (n + 2 ^ n)} (h : v.val < n) :
    rank r v = r ⟨v.val, h⟩ + 1 := by
  simp [rank, h]

/-- The hidden-variable DAG of an ADMG is acyclic. -/
theorem acyclic_hidden {G : MixedGraph n} (hG : G.Acyclic) :
    IdTheory.Acyclic G.hidden := by
  obtain ⟨r, hr⟩ := hG
  refine ⟨rank r, ?_⟩
  intro v u hu
  by_cases hv : v.val < n
  · simp only [hidden, hv, ↓reduceDIte] at hu
    rw [rank_of_lt r hv]
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1
      rw [rank_castAdd]
      have := hr ⟨v.val, hv⟩ j hj
      omega
    · rw [rank_of_le r (Finset.mem_filter.mp h2).2.1]
      omega
  · simp [hidden, hv] at hu

/-- `F` identifies `P(y | do t)` on the ADMG `G`: on its hidden-variable
DAG, for every finite value space. -/
def ValidMixed (G : MixedGraph n) (F : Term (Fin n)) (T Y : Fin n) : Prop :=
  ValidAll G.hidden (F.map (Fin.castAdd (2 ^ n))) (Fin.castAdd (2 ^ n) T)
    (Fin.castAdd (2 ^ n) Y)

end MixedGraph

/-- The criterion holds on the ADMG `G` under the binding `r`. -/
def Crit.HoldsMixed {k n : ℕ} (c : Crit k) (G : MixedGraph n)
    (r : Fin k → Fin n) : Prop :=
  c.Holds G.hidden (Fin.castAdd (2 ^ n) ∘ r)

theorem Term.map_map {a b c : ℕ} (f : Fin a → Fin b) (g : Fin b → Fin c)
    (F : Term (Fin a)) : (F.map f).map g = F.map (g ∘ f) := by
  simp [Term.map, Finset.image_image, Function.comp_def]

/-- **Sufficiency on ADMGs.** -/
def SufficientMixed {k : ℕ} (F : Term (Fin (k + 2))) (c : Crit (k + 2)) :
    Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r → c.HoldsMixed G r →
      G.ValidMixed (F.map r) (r 0) (r 1)

/-- **Necessity on ADMGs.** -/
def NecessaryMixed {k : ℕ} (F : Term (Fin (k + 2))) (c : Crit (k + 2)) :
    Prop :=
  ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ r : Fin (k + 2) → Fin n, Function.Injective r →
      G.ValidMixed (F.map r) (r 0) (r 1) → c.HoldsMixed G r

/-- Sufficiency on every DAG gives sufficiency on every ADMG. -/
theorem Sufficient.mixed {k : ℕ} {F : Term (Fin (k + 2))} {c : Crit (k + 2)}
    (h : Sufficient F c) : SufficientMixed F c := by
  intro hdo n G hG r hr hc
  have hv := h hdo (n + 2 ^ n) G.hidden (MixedGraph.acyclic_hidden hG)
    (Fin.castAdd (2 ^ n) ∘ r) ((Fin.castAdd_injective _ _).comp hr) hc
  unfold MixedGraph.ValidMixed
  rw [Term.map_map]
  exact hv

/-- Necessity on every DAG gives necessity on every ADMG. -/
theorem Necessary.mixed {k : ℕ} {F : Term (Fin (k + 2))} {c : Crit (k + 2)}
    (h : Necessary F c) : NecessaryMixed F c := by
  intro n G hG r hr hv
  unfold MixedGraph.ValidMixed at hv
  rw [Term.map_map] at hv
  exact h (n + 2 ^ n) G.hidden (MixedGraph.acyclic_hidden hG)
    (Fin.castAdd (2 ^ n) ∘ r) ((Fin.castAdd_injective _ _).comp hr) hv

end

end IdTheory
