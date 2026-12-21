import IdTheory.ADMG
import IdTheory.Route

/-!
# Exact characterizations over all ADMGs

Validity is closed under deleting edges (`ValidAll.anti`). So if every
ADMG either lies inside an ADMG on which the formula is valid or contains
one on which it is invalid, the formula is valid exactly on the ADMGs that
contain none of the invalid ones. The covering condition is a finite check
over all acyclic ADMGs on the given observed nodes (`coverage`).
-/

namespace IdTheory

/-- The orders of the four observed nodes. -/
def orders : List (List ℕ) := [0, 1, 2, 3].permutations

/-- The directed edges of `d` (its low 12 bits) follow some order. -/
def acyclicDir (d : ℕ) : Bool :=
  orders.any fun σ => (List.range 4).all fun a => (List.range 4).all fun b =>
    a == b || !d.testBit (dirBit a b) || decide (σ.idxOf a < σ.idxOf b)

/-- Every edge of `h` joins observed nodes in the bit set `nodes`. -/
def nodesOk (nodes h : ℕ) : Bool :=
  ((List.range 4).all fun a => (List.range 4).all fun b =>
    a == b || !h.testBit (dirBit a b) || (nodes.testBit a && nodes.testBit b)) &&
  (List.range 6).all fun p => !h.testBit (12 + p) ||
    match pairs[p]? with
    | some (a, b) => nodes.testBit a && nodes.testBit b
    | none => false

/-- The ADMGs of the theorems: acyclic, on the observed nodes `nodes`. -/
def InDomain (nodes : ℕ) (h : ADMG) : Prop :=
  h < 2 ^ 18 ∧ acyclicDir (h % 4096) = true ∧ nodesOk nodes h = true

/-- Every ADMG in the domain lies inside some `g ∈ valid` or contains some
`g ∈ invalid`. -/
def coverage (nodes : ℕ) (valid invalid : List ADMG) : Bool :=
  (List.range 4096).all fun d => !acyclicDir d ||
    (List.range 64).all fun b => !nodesOk nodes (d + 4096 * b) ||
      valid.any (fun g => (d + 4096 * b) &&& g == d + 4096 * b) ||
      invalid.any (fun g => g &&& (d + 4096 * b) == g)

theorem coverage_spec {nodes : ℕ} {valid invalid : List ADMG}
    (hc : coverage nodes valid invalid = true) {h : ADMG} (hh : InDomain nodes h) :
    (∃ g ∈ valid, ADMG.Sub h g) ∨ ∃ g ∈ invalid, ADMG.Sub g h := by
  obtain ⟨hlt, hacyc, hnodes⟩ := hh
  have hdec : h % 4096 + 4096 * (h / 4096) = h := Nat.mod_add_div h 4096
  have hd : h % 4096 < 4096 := Nat.mod_lt _ (by norm_num)
  have hb : h / 4096 < 64 := by omega
  unfold coverage at hc
  rw [List.all_eq_true] at hc
  have h1 := hc _ (List.mem_range.2 hd)
  rw [hacyc, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 _ (List.mem_range.2 hb)
  rw [hdec, hnodes, Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true,
    List.any_eq_true] at h2
  rcases h2 with ⟨g, hg, e⟩ | ⟨g, hg, e⟩
  · exact Or.inl ⟨g, hg, by simpa using e⟩
  · exact Or.inr ⟨g, hg, by simpa using e⟩

/-- The do-calculus for every finite value space on `Fin 10`. -/
def DoCalculusAll : Prop := ∀ card : Fin 10 → ℕ, DoCalculus (Fin 10) fun i => Fin (card i)

/-- **Characterization.** Given sufficiency on `valid`, necessity on
`invalid` and the covering check, `F` is valid on an ADMG of the domain
exactly when the ADMG contains no ADMG of `invalid`. -/
theorem characterization {F : Term (Fin 10)} {nodes : ℕ} {valid invalid : List ADMG}
    (hv : ∀ g ∈ valid, ValidAll (ADMG.graph g) F)
    (hi : ∀ g ∈ invalid, ¬ ValidAll (ADMG.graph g) F)
    (hc : coverage nodes valid invalid = true) {h : ADMG} (hh : InDomain nodes h) :
    ValidAll (ADMG.graph h) F ↔ ¬ ∃ g ∈ invalid, ADMG.Sub g h := by
  constructor
  · rintro hvh ⟨g, hg, s⟩
    exact hi g hg (hvh.anti s)
  · intro hn
    rcases coverage_spec hc hh with ⟨g, hg, s⟩ | hs
    · exact (hv g hg).anti s
    · exact absurd hs hn

end IdTheory
