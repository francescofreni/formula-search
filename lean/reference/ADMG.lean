import IdTheory.Basic

/-!
# ADMGs over four observed nodes, and counterexample models

The observed nodes are `T Y A B = 0 1 2 3`. Bidirected edges are indexed by
the six unordered pairs, and the bidirected edge `p` is realized by the
latent variable `4 + p`, a parent of both ends. So every ADMG over the four
nodes is a graph on `Fin 10`. An ADMG is stored as a bit mask, so that
subgraphs are decided by bitwise operations.

A counterexample model has rational tables. Each variable has one or two
states; a two-state variable takes the value `1` with probability
`q i c`, where `c` encodes the values of its listed parents.
-/

open Finset

namespace IdTheory

/-- The unordered pairs of observed nodes, in the order of the latents. -/
def pairs : List (ℕ × ℕ) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- Whether observed node `i` is an end of pair `p`. -/
def pairHas (p i : ℕ) : Bool :=
  match pairs[p]? with
  | some (a, b) => a == i || b == i
  | none => false

/-- The bit of the directed edge `a → b` (`a ≠ b`): `3 a + b'`, where `b'`
numbers the nodes other than `a`. -/
def dirBit (a b : ℕ) : ℕ := 3 * a + (if b < a then b else b - 1)

/-- An ADMG over `T Y A B`, as a bit mask: bit `dirBit a b` is the
directed edge `a → b`, and bit `12 + p` is the bidirected edge of pair
`p`. -/
abbrev ADMG := ℕ

/-- `j` is a parent of `i` in the realization of `g`. -/
def ADMG.edge (g : ADMG) (i j : Fin 10) : Bool :=
  if i.val < 4 then
    if j.val < 4 then j.val != i.val && g.testBit (dirBit j.val i.val)
    else g.testBit (8 + j.val) && pairHas (j.val - 4) i.val
  else false

/-- The realization of `g` as a graph with latent variables. -/
def ADMG.graph (g : ADMG) : Graph (Fin 10) := fun i => univ.filter fun j => g.edge i j = true

/-- `g` is a subgraph of `h`. -/
def ADMG.Sub (g h : ADMG) : Prop := g &&& h = g

instance (g h : ADMG) : Decidable (ADMG.Sub g h) := by unfold ADMG.Sub; infer_instance

theorem ADMG.testBit_of_sub {g h : ADMG} (s : ADMG.Sub g h) {k : ℕ} (hk : g.testBit k = true) :
    h.testBit k = true := by
  have := congrArg (fun n => n.testBit k) s
  simp only [Nat.testBit_land, hk, Bool.true_and] at this
  exact this

theorem ADMG.graph_sub {g h : ADMG} (s : ADMG.Sub g h) : (ADMG.graph g).Sub (ADMG.graph h) := by
  intro i j hj
  simp only [ADMG.graph, mem_filter, mem_univ, true_and, ADMG.edge] at hj ⊢
  split_ifs at hj ⊢ with h1 h2
  · rw [Bool.and_eq_true] at hj ⊢
    exact ⟨hj.1, ADMG.testBit_of_sub s hj.2⟩
  · rw [Bool.and_eq_true] at hj ⊢
    exact ⟨ADMG.testBit_of_sub s hj.1, hj.2⟩

/-- `F` identifies `P(y | do t)` on `G` for all finite value spaces. -/
def ValidAll (G : Graph (Fin 10)) (F : Term (Fin 10)) : Prop :=
  ∀ card : Fin 10 → ℕ, Valid G (fun i => Fin (card i)) F 0 1

/-- **Monotonicity on ADMGs.** -/
theorem ValidAll.anti {g h : ADMG} (s : ADMG.Sub g h) {F : Term (Fin 10)}
    (hv : ValidAll (ADMG.graph h) F) : ValidAll (ADMG.graph g) F :=
  fun card => (hv card).anti (ADMG.graph_sub s)

/-! ## Rational counterexample models -/

/-- A counterexample model: parents read by each table, and the
probabilities of value `1`, as a list of `((variable, code), q)`. -/
structure Witness where
  card : Fin 10 → ℕ
  pa : Fin 10 → List (Fin 10)
  table : List ((ℕ × ℕ) × ℚ)

namespace Witness

variable (W : Witness)

/-- Values of the variables. -/
abbrev Val := fun i => Fin (W.card i)

/-- The code of the listed parents' values. -/
def code (i : Fin 10) (x : ∀ j, W.Val j) : ℕ :=
  (W.pa i).foldr (fun j c => 2 * c + (x j).val) 0

/-- The probability of value `1`. -/
def q (i : Fin 10) (c : ℕ) : ℚ := ((W.table.lookup (i.val, c)).getD (1 / 2))

/-- The table of variable `i`, over a field. -/
def cptQ (i : Fin 10) (x : ∀ j, W.Val j) (v : W.Val i) : ℚ :=
  if W.card i = 1 then 1 else if v.val = 1 then W.q i (W.code i x) else 1 - W.q i (W.code i x)

/-- The checkable conditions of a counterexample model on `G`. -/
structure Ok (G : Graph (Fin 10)) : Prop where
  pa_sub : ∀ i, ∀ j ∈ W.pa i, j ∈ G i
  card : ∀ i, W.card i = 1 ∨ W.card i = 2
  table : ∀ e ∈ W.table, 0 < e.2 ∧ e.2 < 1

theorem Ok.card_pos {G : Graph (Fin 10)} {W : Witness} (h : W.Ok G) (i : Fin 10) :
    0 < W.card i := by
  rcases h.card i with e | e <;> omega

/-- The assignment with values `v`, reduced to the value spaces. -/
def point (hc : ∀ i, 0 < W.card i) (v : Fin 10 → ℕ) : ∀ j, W.Val j :=
  fun j => ⟨v j % W.card j, Nat.mod_lt _ (hc j)⟩

theorem q_bounds (i : Fin 10) (c : ℕ) (h : ∀ e ∈ W.table, 0 < e.2 ∧ e.2 < 1) :
    0 < W.q i c ∧ W.q i c < 1 := by
  unfold q
  cases hl : W.table.lookup (i.val, c) with
  | none => norm_num
  | some r =>
    simp only [Option.getD_some]
    obtain ⟨k, hk⟩ : ∃ k, ((k, r) : (ℕ × ℕ) × ℚ) ∈ W.table := by
      induction W.table with
      | nil => simp at hl
      | cons a l ih =>
        rcases a with ⟨k', r'⟩
        by_cases hk : (i.val, c) = k'
        · subst hk; simp at hl; subst hl; exact ⟨_, List.mem_cons_self⟩
        · rw [List.lookup_cons_of_ne _ _ (Ne.symm hk)] at hl
          · obtain ⟨k, hk⟩ := ih hl
            exact ⟨k, List.mem_cons_of_mem _ hk⟩
    exact h _ hk

theorem code_local {G : Graph (Fin 10)} (h : W.Ok G) (i : Fin 10) (x x' : ∀ j, W.Val j)
    (e : ∀ j ∈ G i, x j = x' j) : W.code i x = W.code i x' := by
  unfold code
  have : ∀ j ∈ W.pa i, x j = x' j := fun j hj => e j (h.pa_sub i j hj)
  induction W.pa i with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [ih fun j hj => this j (List.mem_cons_of_mem _ hj), this a List.mem_cons_self]

theorem cptQ_pos {G : Graph (Fin 10)} (h : W.Ok G) (i : Fin 10) (x : ∀ j, W.Val j)
    (v : W.Val i) : 0 < W.cptQ i x v := by
  have b := W.q_bounds i (W.code i x) h.table
  unfold cptQ
  split_ifs <;> linarith [b.1, b.2]

theorem cptQ_norm {G : Graph (Fin 10)} (h : W.Ok G) (i : Fin 10) (x : ∀ j, W.Val j) :
    ∑ v, W.cptQ i x v = 1 := by
  have key : ∀ n (hn : W.card i = n), ∑ v : Fin (W.card i), W.cptQ i x v =
      ∑ k ∈ range n, (if n = 1 then 1 else if k = 1 then W.q i (W.code i x)
        else 1 - W.q i (W.code i x)) := by
    intro n hn
    rw [Fin.sum_univ_eq_sum_range (fun k => if W.card i = 1 then (1 : ℚ) else
      if k = 1 then W.q i (W.code i x) else 1 - W.q i (W.code i x)), hn]
  rcases h.card i with h1 | h2
  · rw [key 1 h1]; simp
  · rw [key 2 h2]; simp [sum_range_succ]

/-- The real model given by a counterexample. -/
noncomputable def model {G : Graph (Fin 10)} (h : W.Ok G) : Model G W.Val where
  cpt i x v := (W.cptQ i x v : ℝ)
  local_ i x x' e := by
    funext v; simp only [cptQ, W.code_local h i x x' e]
  pos i x v := by exact_mod_cast W.cptQ_pos h i x v
  norm i x := by rw [← Rat.cast_sum, W.cptQ_norm h i x, Rat.cast_one]

/-- The observational law, in `ℚ`. -/
def jointQ (x : ∀ j, W.Val j) : ℚ := ∏ i, W.cptQ i x (x i)

/-- The law under `do(X = x0 on X)`, in `ℚ`. -/
def doJointQ (X : Finset (Fin 10)) (x0 x : ∀ j, W.Val j) : ℚ :=
  if ∀ i ∈ X, x i = x0 i then ∏ i ∈ univ \ X, W.cptQ i x (x i) else 0

end Witness

/-! ## Casting from `ℚ` to `ℝ` -/

section Cast

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem marg_cast (f : (∀ j, V j) → ℚ) (S : Finset ι) (x : ∀ j, V j) :
    marg (fun z => (f z : ℝ)) S x = ((marg f S x : ℚ) : ℝ) := by
  simp [marg]

theorem cond_cast (f : (∀ j, V j) → ℚ) (S C : Finset ι) (x : ∀ j, V j) :
    cond (fun z => (f z : ℝ)) S C x = ((cond f S C x : ℚ) : ℝ) := by
  simp [cond, marg_cast]

theorem eval_cast (F : Term ι) (f : (∀ j, V j) → ℚ) (x : ∀ j, V j) :
    F.eval (fun z => (f z : ℝ)) x = ((F.eval f x : ℚ) : ℝ) := by
  simp only [Term.eval, cond_cast, Rat.cast_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [Rat.cast_list_prod, List.map_map]
  rfl

end Cast

namespace Witness

variable (W : Witness)

/-- A counterexample refutes validity. -/
theorem not_valid {G : Graph (Fin 10)} (h : W.Ok G) (F : Term (Fin 10))
    (x : ∀ j, W.Val j)
    (ne : F.eval W.jointQ x ≠ marg (W.doJointQ {0} x) {1} x) :
    ¬ Valid G W.Val F 0 1 := by
  intro hv
  have e := hv (W.model h) x
  have hj : (W.model h).joint = fun z => ((W.jointQ z : ℚ) : ℝ) := by
    funext z; simp [Model.joint, jointQ, model]
  have hd : (W.model h).doJoint {0} x = fun z => ((W.doJointQ {0} x z : ℚ) : ℝ) := by
    funext z; simp only [Model.doJoint, doJointQ, model]; split_ifs <;> simp
  rw [hj, eval_cast, Model.effect, hd, marg_cast] at e
  exact ne (by exact_mod_cast e)

theorem not_validAll {G : Graph (Fin 10)} (h : W.Ok G) (F : Term (Fin 10))
    (x : ∀ j, W.Val j)
    (ne : F.eval W.jointQ x ≠ marg (W.doJointQ {0} x) {1} x) :
    ¬ ValidAll G F := fun hv => W.not_valid h F x ne (hv W.card)

end Witness

end IdTheory
