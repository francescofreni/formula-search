import IdTheory.Formula

/-!
# Formulas whose roles are sets of variables

`Formula` binds every role to one variable. Here a role is bound to a
finite set of variables, as the adjustment set of the back-door criterion
is: `P(a | b, t)` becomes the joint conditional of all variables of `A`
given all variables of `B` and the treatment, and a sum over `a` runs over
the values of every variable of `A`. The treatment and the outcome stay
single variables. The sets are pairwise disjoint and may be empty: a sum
over an empty set is its body, and a conditional of an empty set is one.

A graph condition is any property of a graph and a binding. The condition
of a criterion `c`, `c.sets`, reads a list of roles as the union of their
sets, and `anc u v` as "some variable of `u` is an ancestor of some
variable of `v`".

`Formula.SetSufficient.single` and `Formula.SetNecessary.single` show that
the statements for sets contain the statements for single variables, and
`Formula.SetSufficient.mixed` and `Formula.SetNecessary.mixed` carry them to ADMGs.
-/

open Finset

namespace IdTheory

/-- An expression in conditional probabilities `P(U | C)` of sets. -/
inductive SetFormula (ι : Type*)
  | prob (U C : Finset ι)
  | mul (F G : SetFormula ι)
  | sum (S : Finset ι) (F : SetFormula ι)
  | div (F G : SetFormula ι)

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {K : Type*} [Field K]

namespace SetFormula

/-- The value of a formula on the law `P`, with the free variables read
from `x`. -/
def eval (P : (∀ j, V j) → K) : SetFormula ι → (∀ j, V j) → K
  | .prob U C, x => cond P U C x
  | .mul F G, x => F.eval P x * G.eval P x
  | .sum S F, x =>
      ∑ z ∈ univ.filter (fun z : ∀ j, V j => ∀ i ∉ S, z i = x i), F.eval P z
  | .div F G, x => F.eval P x / G.eval P x

theorem eval_prob (P : (∀ j, V j) → K) (U C : Finset ι) (x : ∀ j, V j) :
    (SetFormula.prob U C).eval P x = cond P U C x := rfl

theorem eval_mul (P : (∀ j, V j) → K) (F G : SetFormula ι) (x : ∀ j, V j) :
    (SetFormula.mul F G).eval P x = F.eval P x * G.eval P x := rfl

theorem eval_sum (P : (∀ j, V j) → K) (S : Finset ι) (F : SetFormula ι)
    (x : ∀ j, V j) :
    (SetFormula.sum S F).eval P x =
      ∑ z ∈ univ.filter (fun z : ∀ j, V j => ∀ i ∉ S, z i = x i), F.eval P z := rfl

theorem eval_div (P : (∀ j, V j) → K) (F G : SetFormula ι) (x : ∀ j, V j) :
    (SetFormula.div F G).eval P x = F.eval P x / G.eval P x := rfl

/-- `F` identifies `P(y | do t)` on `G` for the value spaces `V`. -/
def Valid (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (F : SetFormula ι) (T Y : ι) : Prop :=
  ∀ (M : Model G V) (x : ∀ j, V j), F.eval M.joint x = M.effect T Y x

/-- `F` identifies `P(y | do t)` on `G` for every finite value space. -/
def ValidAll {n : ℕ} (G : Graph (Fin n)) (F : SetFormula (Fin n))
    (T Y : Fin n) : Prop :=
  ∀ card : Fin n → ℕ, SetFormula.Valid G (fun i => Fin (card i)) F T Y

/-- Validity is closed under deleting edges. -/
theorem Valid.anti {G H : Graph ι} (h : G.Sub H) {F : SetFormula ι} {T Y : ι}
    (hv : SetFormula.Valid H V F T Y) : SetFormula.Valid G V F T Y :=
  fun M x => hv (M.lift h) x

/-- The formula with its variables renamed by `r`. -/
def map {κ : Type*} [DecidableEq κ] (r : ι → κ) : SetFormula ι → SetFormula κ
  | .prob U C => .prob (U.image r) (C.image r)
  | .mul F G => .mul (F.map r) (G.map r)
  | .sum S F => .sum (S.image r) (F.map r)
  | .div F G => .div (F.map r) (G.map r)

end SetFormula

/-- The formula of a shape with every role `i` bound to the set `R i`. -/
def Formula.bindSets {k : ℕ} {κ : Type*} [DecidableEq κ]
    (R : Fin k → Finset κ) : Formula (Fin k) → SetFormula κ
  | .prob v C => .prob (R v) (C.biUnion R)
  | .mul F G => .mul (F.bindSets R) (G.bindSets R)
  | .sum S F => .sum (S.biUnion R) (F.bindSets R)
  | .div F G => .div (F.bindSets R) (G.bindSets R)

/-! ## Graph conditions -/

/-- A property of a graph and a binding of `k` roles to sets of nodes. -/
abbrev GraphCond (k : ℕ) :=
  ∀ n : ℕ, Graph (Fin n) → (Fin k → Finset (Fin n)) → Prop

/-- The union of the sets of a list of roles. -/
def roleUnion {k : ℕ} (R : Fin k → Finset ι) (L : List (Fin k)) : Finset ι :=
  L.toFinset.biUnion R

/-- The mutilated graph, for roles bound to sets. -/
def Mut.graphSets {k : ℕ} (m : Mut k) (G : Graph ι) (R : Fin k → Finset ι) :
    Graph ι :=
  IdTheory.under (IdTheory.bar G (roleUnion R m.bar)) (roleUnion R m.under)

/-- The criterion holds on `G` with its roles bound to the sets `R`. -/
def Crit.HoldsSets {k : ℕ} (G : Graph ι) (R : Fin k → Finset ι) :
    Crit k → Prop
  | .tt => True
  | .ff => False
  | .dsep m X Z S =>
      DSep (m.graphSets G R) (roleUnion R X) (roleUnion R Z) (roleUnion R S)
  | .anc m u v => ∃ i ∈ R u, i ∈ ancestors (m.graphSets G R) (R v)
  | .and p q => p.HoldsSets G R ∧ q.HoldsSets G R
  | .or p q => p.HoldsSets G R ∨ q.HoldsSets G R
  | .not p => ¬ p.HoldsSets G R

/-- The graph condition of a criterion. -/
def Crit.sets {k : ℕ} (c : Crit k) : GraphCond k := fun _ G R => c.HoldsSets G R

/-- `R` without the variable `v` of the summed role `i`. -/
def remove {k : ℕ} (R : Fin (k + 2) → Finset ι) (i : Fin k) (v : ι) :
    Fin (k + 2) → Finset ι :=
  Function.update R i.succ.succ (R i.succ.succ \ {v})

/-- `R` without the variable `v` of the summed role `i`, and `{v}` as one
more role after the others. -/
def isolateRole {k : ℕ} (R : Fin (k + 2) → Finset ι) (i : Fin k) (v : ι) :
    Fin (k + 2 + 1) → Finset ι :=
  Fin.snoc (α := fun _ => Finset ι) (remove R i v) {v}

/-- The criterion `c` holds after removing variables from the summed roles
one at a time. A variable `v` of role `i` may be removed when `drop i`
holds, a criterion about the remaining sets and, as its last role, `v`. -/
inductive Crit.Pruned {k : ℕ} (c : Crit (k + 2))
    (drop : Fin k → Crit (k + 2 + 1)) (G : Graph ι) :
    (Fin (k + 2) → Finset ι) → Prop
  | base (R : Fin (k + 2) → Finset ι) : c.HoldsSets G R → Crit.Pruned c drop G R
  | step (R : Fin (k + 2) → Finset ι) (i : Fin k) (v : ι) :
      v ∈ R i.succ.succ → (drop i).HoldsSets G (isolateRole R i v) →
      Crit.Pruned c drop G (remove R i v) → Crit.Pruned c drop G R

/-- The graph condition "`c` holds after removing variables by `drop`". -/
def Crit.pruned {k : ℕ} (c : Crit (k + 2)) (drop : Fin k → Crit (k + 2 + 1)) :
    GraphCond (k + 2) := fun _ G R => Crit.Pruned c drop G R

instance Crit.decHoldsSets {k : ℕ} (G : Graph ι) (R : Fin k → Finset ι) :
    ∀ c : Crit k, Decidable (c.HoldsSets G R)
  | .tt => isTrue trivial
  | .ff => isFalse id
  | .dsep m X Z S => by unfold Crit.HoldsSets; infer_instance
  | .anc m u v => by unfold Crit.HoldsSets; infer_instance
  | .and p q => by
      unfold Crit.HoldsSets
      haveI := Crit.decHoldsSets G R p; haveI := Crit.decHoldsSets G R q
      infer_instance
  | .or p q => by
      unfold Crit.HoldsSets
      haveI := Crit.decHoldsSets G R p; haveI := Crit.decHoldsSets G R q
      infer_instance
  | .not p => by
      unfold Crit.HoldsSets
      haveI := Crit.decHoldsSets G R p; infer_instance

/-! ## The statements -/

/-- A binding of the roles of a shape: the treatment `t` and the outcome
`y` are single variables, and the roles are pairwise disjoint sets. -/
structure Binding {k n : ℕ} (R : Fin (k + 2) → Finset (Fin n))
    (t y : Fin n) : Prop where
  treatment : R 0 = {t}
  outcome : R 1 = {y}
  disjoint : ∀ i j, i ≠ j → Disjoint (R i) (R j)

namespace Formula

/-- **Sufficiency for sets.** Assuming the do-calculus, on every DAG of any
size and for every binding of the roles to disjoint sets, the condition
implies that the bound formula identifies `P(y | do t)`. -/
def SetSufficient {k : ℕ} (F : Formula (Fin (k + 2)))
    (c : GraphCond (k + 2)) : Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin (k + 2) → Finset (Fin n)) (t y : Fin n), Binding R t y →
      c n G R → SetFormula.ValidAll G (F.bindSets R) t y

/-- **Necessity for sets.** On every DAG of any size and for every binding
of the roles to disjoint sets, if the bound formula identifies
`P(y | do t)` then the condition holds. -/
def SetNecessary {k : ℕ} (F : Formula (Fin (k + 2)))
    (c : GraphCond (k + 2)) : Prop :=
  ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
    ∀ (R : Fin (k + 2) → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → c n G R

/-- Sufficiency with removals contains sufficiency of the criterion itself:
the set version of the criterion, as the back-door criterion is. -/
theorem SetSufficient.of_pruned {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : Crit (k + 2)} {drop : Fin k → Crit (k + 2 + 1)}
    (h : SetSufficient F (c.pruned drop)) : SetSufficient F c.sets :=
  fun hdo n G hG R t y hR hc => h hdo n G hG R t y hR (Crit.Pruned.base R hc)

/-! ## ADMGs -/

/-- The sets as sets of nodes of the hidden-variable DAG. -/
def hiddenSets {k n : ℕ} (R : Fin k → Finset (Fin n)) :
    Fin k → Finset (Fin (n + 2 ^ n)) :=
  fun i => (R i).image (Fin.castAdd (2 ^ n))

/-- **Sufficiency for sets on ADMGs.** The condition and the validity are
those of the hidden-variable DAG. -/
def SetSufficientMixed {k : ℕ} (F : Formula (Fin (k + 2)))
    (c : GraphCond (k + 2)) : Prop :=
  DoCalculusAll → ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ (R : Fin (k + 2) → Finset (Fin n)) (t y : Fin n), Binding R t y →
      c (n + 2 ^ n) G.hidden (hiddenSets R) →
        SetFormula.ValidAll G.hidden ((F.bindSets R).map (Fin.castAdd (2 ^ n)))
          (Fin.castAdd (2 ^ n) t) (Fin.castAdd (2 ^ n) y)

/-- **Necessity for sets on ADMGs.** -/
def SetNecessaryMixed {k : ℕ} (F : Formula (Fin (k + 2)))
    (c : GraphCond (k + 2)) : Prop :=
  ∀ (n : ℕ) (G : MixedGraph n), G.Acyclic →
    ∀ (R : Fin (k + 2) → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G.hidden ((F.bindSets R).map (Fin.castAdd (2 ^ n)))
          (Fin.castAdd (2 ^ n) t) (Fin.castAdd (2 ^ n) y) →
        c (n + 2 ^ n) G.hidden (hiddenSets R)

theorem biUnion_hiddenSets {k n : ℕ} (R : Fin k → Finset (Fin n))
    (S : Finset (Fin k)) :
    (S.biUnion R).image (Fin.castAdd (2 ^ n)) = S.biUnion (hiddenSets R) := by
  ext i
  simp only [hiddenSets, Finset.mem_image, Finset.mem_biUnion]
  constructor
  · rintro ⟨j, ⟨a, ha, hj⟩, rfl⟩
    exact ⟨a, ha, j, hj, rfl⟩
  · rintro ⟨a, ha, j, hj, rfl⟩
    exact ⟨j, ⟨a, ha, hj⟩, rfl⟩

theorem bindSets_map {k n : ℕ} (R : Fin k → Finset (Fin n))
    (F : Formula (Fin k)) :
    (F.bindSets R).map (Fin.castAdd (2 ^ n)) = F.bindSets (hiddenSets R) := by
  induction F with
  | prob v C =>
      simp only [Formula.bindSets, SetFormula.map, biUnion_hiddenSets]
      rfl
  | mul F G hF hG => simp only [Formula.bindSets, SetFormula.map, hF, hG]
  | sum S F hF =>
      simp only [Formula.bindSets, SetFormula.map, hF, biUnion_hiddenSets]
  | div F G hF hG => simp only [Formula.bindSets, SetFormula.map, hF, hG]

theorem binding_hidden {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (h : Binding R t y) :
    Binding (hiddenSets R) (Fin.castAdd (2 ^ n) t) (Fin.castAdd (2 ^ n) y) where
  treatment := by simp [hiddenSets, h.treatment]
  outcome := by simp [hiddenSets, h.outcome]
  disjoint i j hij :=
    (Finset.disjoint_image (Fin.castAdd_injective _ _)).mpr (h.disjoint i j hij)

theorem SetSufficient.mixed {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : GraphCond (k + 2)} (h : SetSufficient F c) : SetSufficientMixed F c := by
  intro hdo n G hG R t y hR hc
  rw [bindSets_map]
  exact h hdo _ G.hidden (MixedGraph.acyclic_hidden hG) _ _ _
    (binding_hidden hR) hc

theorem SetNecessary.mixed {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : GraphCond (k + 2)} (h : SetNecessary F c) : SetNecessaryMixed F c := by
  intro n G hG R t y hR hv
  rw [bindSets_map] at hv
  exact h _ G.hidden (MixedGraph.acyclic_hidden hG) _ _ _
    (binding_hidden hR) hv

/-! ## Agreement with single variables -/

/-- The binding of every role to one variable. -/
def singles {k : ℕ} {κ : Type*} (r : Fin k → κ) : Fin k → Finset κ :=
  fun i => {r i}

theorem biUnion_singles {k : ℕ} {κ : Type*} [DecidableEq κ] (r : Fin k → κ)
    (S : Finset (Fin k)) : S.biUnion (singles r) = S.image r := by
  ext i
  simp [singles, eq_comm]

theorem eval_singles {k : ℕ} (P : (∀ j, V j) → K) (r : Fin k → ι)
    (F : Formula (Fin k)) (x : ∀ j, V j) :
    (F.bindSets (singles r)).eval P x = (F.map r).eval P x := by
  induction F generalizing x with
  | prob v C =>
      simp only [Formula.bindSets, SetFormula.eval_prob, Formula.map,
        Formula.eval_prob, biUnion_singles]
      rfl
  | mul F G hF hG =>
      simp only [Formula.bindSets, SetFormula.eval_mul, Formula.map,
        Formula.eval_mul, hF, hG]
  | sum S F hF =>
      simp only [Formula.bindSets, SetFormula.eval_sum, Formula.map,
        Formula.eval_sum, hF, biUnion_singles]
  | div F G hF hG =>
      simp only [Formula.bindSets, SetFormula.eval_div, Formula.map,
        Formula.eval_div, hF, hG]

theorem validAll_singles {k n : ℕ} (G : Graph (Fin n)) (r : Fin k → Fin n)
    (F : Formula (Fin k)) (t y : Fin n) :
    SetFormula.ValidAll G (F.bindSets (singles r)) t y ↔
      Formula.ValidAll G (F.map r) t y := by
  simp only [SetFormula.ValidAll, SetFormula.Valid, Formula.ValidAll,
    Formula.Valid, eval_singles]

omit [Fintype ι] in
theorem roleUnion_singles {k : ℕ} (r : Fin k → ι) (L : List (Fin k)) :
    roleUnion (singles r) L = roleSet r L := by
  ext i
  simp [roleUnion, singles, roleSet]
  constructor <;> rintro ⟨a, ha, h⟩ <;> exact ⟨a, ha, h.symm⟩

theorem holdsSets_singles {k : ℕ} (G : Graph ι) (r : Fin k → ι) (c : Crit k) :
    c.HoldsSets G (singles r) ↔ c.Holds G r := by
  induction c with
  | tt => rfl
  | ff => rfl
  | dsep m X Z S =>
      simp only [Crit.HoldsSets, Crit.Holds, Mut.graphSets, Mut.graph,
        roleUnion_singles]
  | anc m u v =>
      simp only [Crit.HoldsSets, Crit.Holds, Mut.graphSets, Mut.graph,
        roleUnion_singles]
      simp [singles]
  | and p q hp hq => simp only [Crit.HoldsSets, Crit.Holds, hp, hq]
  | or p q hp hq => simp only [Crit.HoldsSets, Crit.Holds, hp, hq]
  | not p hp => simp only [Crit.HoldsSets, Crit.Holds, hp]

theorem binding_singles {k n : ℕ} {r : Fin (k + 2) → Fin n}
    (hr : Function.Injective r) : Binding (singles r) (r 0) (r 1) where
  treatment := rfl
  outcome := rfl
  disjoint i j hij := by simpa [singles] using hr.ne hij

/-- The statement for sets contains the one for single variables. -/
theorem SetSufficient.single {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : Crit (k + 2)} (h : SetSufficient F c.sets) : Sufficient F c := by
  intro hdo n G hG r hr hc
  exact (validAll_singles G r F _ _).mp
    (h hdo n G hG _ _ _ (binding_singles hr) ((holdsSets_singles G r c).mpr hc))

theorem SetNecessary.single {k : ℕ} {F : Formula (Fin (k + 2))}
    {c : Crit (k + 2)} (h : SetNecessary F c.sets) : Necessary F c := by
  intro n G hG r hr hv
  exact (holdsSets_singles G r c).mp
    (h n G hG _ _ _ (binding_singles hr) ((validAll_singles G r F _ _).mpr hv))

end Formula

end

end IdTheory
