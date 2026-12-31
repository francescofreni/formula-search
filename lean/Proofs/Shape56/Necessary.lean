import IdTheory
import IdTheory.Formula
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape56

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({T} ⊥ {A} | {B, Y} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))
/- The finite checks use binary role values and k independent shared bits.
Bit 0 represents the positive sign. All probabilities in the checks are rational.
The function cube writes out a sum over bit vectors by splitting the first coordinate. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev R := Fin 4
abbrev Bit := Fin 2
abbrev Vec (k : ℕ) := Fin k → Bit
abbrev X := Vec 4
abbrev Table (k : ℕ) := R → X → Vec k → Bit → ℚ
variable {k n : ℕ}

def cube : (k : ℕ) → (Vec k → ℚ) → ℚ
  | 0, f => f (fun _ => 0)
  | k+1, f => cube k (fun w => f (Fin.cons 0 w)) + cube k (fun w => f (Fin.cons 1 w))

theorem cube_sum (f : Vec k → ℚ) : cube k f = ∑ w, f w := by
  induction k with
  | zero =>
    rw [cube, Fintype.sum_eq_single (fun _ => 0)]
    intro b h
    exact (h (by funext i; exact Fin.elim0 i)).elim
  | succ k ih =>
    rw [cube, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Bit)) f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl

def obs (K : Table k) (x : X) : ℚ :=
  cube k fun w => (1/2)^k * (K 0 x w (x 0) * K 1 x w (x 1) * K 2 x w (x 2) * K 3 x w (x 3))

def target (K : Table k) : ℚ :=
  cube 4 fun x => if x 0 = 0 ∧ x 1 = 0 then
    cube k fun w => (1/2)^k * (K 1 x w (x 1) * K 2 x w (x 2) * K 3 x w (x 3))
  else 0

def pm (p : X → ℚ) (S : Finset R) (x : X) : ℚ :=
  cube 4 fun z => if ∀ i ∈ S, z i = x i then p z else 0

def pc (p : X → ℚ) (v : R) (S : Finset R) (x : X) : ℚ :=
  pm p ({v} ∪ S) x / pm p S x

def numerator (p : X → ℚ) (x : X) : ℚ := pc p 0 {1,2,3} x * pc p 1 {3} x
def part (p : X → ℚ) (x : X) : ℚ :=
  pc p 2 {3} x * (pc p 3 ∅ x * (numerator p x /
    (numerator p (Function.update x 1 0) + numerator p (Function.update x 1 1))))
def value (p : X → ℚ) : ℚ :=
  (part p ![0,0,0,0] + part p ![0,0,1,0]) +
  (part p ![0,0,0,1] + part p ![0,0,1,1])

def fair : Bit → ℚ := fun _ => 1/2
def copyB (b : Bit) : Bit → ℚ := fun v => if b = v then 3/4 else 1/4

/- Extend validity to nonnegative tables whose four-role marginal has full support.
Add d to each entry and normalize each row. Strict positivity of every observed
margin ensures that all subexpressions, including the inner normalizer, have
positive limits. -/
noncomputable section
open Filter Topology
variable {G : Graph (Fin n)} {r : R → Fin n}
variable {c : Fin n → ℕ}
abbrev State (c : Fin n → ℕ) := ∀ j, Fin (c j)
abbrev CPT (c : Fin n → ℕ) := ∀ i, State c → Fin (c i) → ℝ

def joint0 (P : CPT c) (z : State c) := ∏ i, P i z (z i)
def cut0 (P : CPT c) (t : Fin n) (z : State c) := ∏ i ∈ univ \ {t}, P i z (z i)
def eff0 (P : CPT c) (t y : Fin n) (z : State c) :=
  ∑ u : State c, if u t = z t ∧ u y = z y then cut0 P t u else 0

lemma model_eff (M : Model G (fun i => Fin (c i))) (t y : Fin n) (z : State c) :
    M.effect t y z = eff0 M.cpt t y z := by
  unfold Model.effect marg eff0
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  simp [Model.doJoint, cut0]
  split_ifs <;> first | rfl | tauto

lemma limEval (J : ℝ → State c → ℝ) (p : State c → ℝ)
    (hp : ∀ S : Finset R, ∀ z, 0 < marg p (S.image r) z)
    (hJ : ∀ z, Tendsto (fun d => J d z) (𝓝[>] 0) (𝓝 (p z)))
    (f : Formula R) (z : State c) :
    0 < (f.map r).eval p z ∧
    Tendsto (fun d => (f.map r).eval (J d) z) (𝓝[>] 0) (𝓝 ((f.map r).eval p z)) := by
  induction f generalizing z with
  | prob v S =>
    have hm (U : Finset (Fin n)) : Tendsto (fun d => marg (J d) U z)
        (𝓝[>] 0) (𝓝 (marg p U z)) :=
      tendsto_finsetSum _ fun i _ => hJ i
    simp only [Formula.map, Formula.eval_prob, cond]
    exact ⟨div_pos (by simpa using hp (insert v S) z) (hp S z),
      (hm _).div (hm _) (hp S z).ne'⟩
  | mul f g ih jh => exact ⟨mul_pos (ih z).1 (jh z).1, (ih z).2.mul (jh z).2⟩
  | div f g ih jh => exact ⟨div_pos (ih z).1 (jh z).1, (ih z).2.div (jh z).2 (jh z).1.ne'⟩
  | sum S f ih =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨sum_pos' (fun w _ => (ih w).1.le) ⟨z, by simp, (ih z).1⟩,
      tendsto_finsetSum _ fun w _ => (ih w).2⟩

lemma atLimit (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (P : CPT c)
    (hl : ∀ i z u, (∀ j ∈ G i, z j = u j) → P i z = P i u)
    (hn : ∀ i z, ∑ v, P i z v = 1) (h0 : ∀ i z v, 0 ≤ P i z v)
    (hp : ∀ S : Finset R, ∀ z, 0 < marg (joint0 P) (S.image r) z) (z : State c) :
    (F.map r).eval (joint0 P) z = eff0 P (r 0) (r 1) z := by
  let Q : ℝ → CPT c := fun d i u v => (P i u v + d) / (1 + ↑(c i) * d)
  have hQ (i u v) : Tendsto (fun d => Q d i u v) (𝓝[>] 0) (𝓝 (P i u v)) := by
    have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := P i u v) |>.add hd).div
      ((tendsto_const_nhds (x := (1:ℝ))).add
        ((tendsto_const_nhds (x := (c i : ℝ))).mul hd)) (by simp)
    simpa [Q, Pi.div_def] using h
  have hprod (s : Finset (Fin n)) (u : State c) :
      Tendsto (fun d => ∏ i ∈ s, Q d i u (u i)) (𝓝[>] 0) (𝓝 (∏ i ∈ s, P i u (u i))) :=
    tendsto_finsetProd s fun i _ => hQ i u (u i)
  have hE : Tendsto (fun d => eff0 (Q d) (r 0) (r 1) z) (𝓝[>] 0)
      (𝓝 (eff0 P (r 0) (r 1) z)) := by
    unfold eff0
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs
    · exact hprod _ _
    · exact tendsto_const_nhds
  refine tendsto_nhds_unique_of_eventuallyEq
    (limEval (r := r) (fun d => joint0 (Q d)) _ hp (hprod univ) F z).2 hE ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  have hd' (i) : 0 < 1 + (c i : ℝ) * d := by positivity
  let M : Model G (fun i => Fin (c i)) := {
    cpt := Q d
    local_ := by intro i u w e; funext v; simp [Q, hl i u w e]
    pos := fun i u v => div_pos (add_pos_of_nonneg_of_pos (h0 i u v) hd) (hd' i)
    norm := by
      intro i u
      simp only [Q, ← sum_div, sum_add_distrib, hn, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, div_self (hd' i).ne'] }
  exact (hv c M z).trans (model_eff M _ _ _)

/- Read the four binary variables through equivalences at the role nodes.
Compute the formula from their joint law, expanding both bindings of sums. -/
def readX (e : ∀ i, Fin (c (r i)) ≃ Bit) (z : State c) : X := fun i => e i (z (r i))

lemma marginal (p : State c → ℝ) (e : ∀ i, Fin (c (r i)) ≃ Bit) (q : X → ℚ)
    (hq : ∀ x, (∑ z, if readX e z = x then p z else 0) = (q x : ℝ))
    (S : Finset R) (z : State c) :
    marg p (S.image r) z = (pm q S (readX e z) : ℝ) := by
  unfold marg pm
  rw [sum_filter, cube_sum, Rat.cast_sum]
  have ex (x : X) : ((if ∀ i ∈ S, x i = readX e z i then q x else 0 : ℚ) : ℝ) =
      ∑ u, if ∀ i ∈ S, x i = readX e z i then (if readX e u = x then p u else 0) else 0 := by
    rw [sum_ite_irrel, hq, sum_const_zero]
    split <;> simp
  simp only [ex]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_eq_single_of_mem (readX e u) (mem_univ _) (by
    intro x _ h
    simp [Ne.symm h])]
  simp [readX]

lemma pm_pos (q : X → ℚ) (hq : ∀ x, 0 < q x) (S : Finset R) (x : X) :
    0 < (pm q S x : ℝ) := by
  unfold pm
  rw [cube_sum]
  have h : 0 < ∑ z, if ∀ i ∈ S, z i = x i then q z else 0 :=
    sum_pos' (fun z _ => by split <;> [exact (hq _).le; exact le_rfl])
      ⟨x, mem_univ _, by simpa using hq x⟩
  exact_mod_cast h

lemma read_up (hr : Function.Injective r) (e : ∀ i, Fin (c (r i)) ≃ Bit)
    (z : State c) (i : R) (b : Bit) :
    readX e (Function.update z (r i) ((e i).symm b)) = Function.update (readX e z) i b := by
  funext j
  by_cases hj : j = i
  · subst j; simp [readX]
  · simp [readX, hj, hr.ne hj]

lemma offBit (e : ∀ i, Fin (c (r i)) ≃ Bit) (i : R) (z : State c)
    (f : State c → ℝ) :
    ∑ u ∈ off {r i} z, f u =
      f (Function.update z (r i) ((e i).symm 0)) + f (Function.update z (r i) ((e i).symm 1)) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton,
    ← Equiv.sum_comp (e i).symm, Fin.sum_univ_two]

lemma calcF (hr : Function.Injective r) (e : ∀ i, Fin (c (r i)) ≃ Bit)
    (p : State c → ℝ) (q : X → ℚ)
    (hm : ∀ S : Finset R, ∀ z, marg p (S.image r) z = (pm q S (readX e z) : ℝ))
    (z : State c) (hz : readX e z = fun _ => 0) :
    (F.map r).eval p z = (value q : ℝ) := by
  have hc (v : R) (S : Finset R) (u : State c) :
      cond p {r v} (S.image r) u = (pc q v S (readX e u) : ℝ) := by
    unfold cond pc
    rw [← image_singleton, ← image_union, hm, hm, Rat.cast_div]
  let N : Formula R := .mul (.prob 0 {1,2,3}) (.prob 1 {3})
  let B : Formula R := .mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div N (.sum {1} N)))
  have hN (u : State c) : (N.map r).eval p u = (numerator q (readX e u) : ℝ) := by
    simp only [N, Formula.map, Formula.eval_mul, Formula.eval_prob, hc, numerator, Rat.cast_mul]
  have hB (u : State c) : (B.map r).eval p u = (part q (readX e u) : ℝ) := by
    change cond p {r 2} (image r {3}) u * (cond p {r 3} (image r ∅) u *
      ((N.map r).eval p u / ∑ w ∈ off (image r {1}) u, (N.map r).eval p w)) = _
    rw [hc, hc, image_singleton, offBit e]
    simp only [hN, read_up hr, part, Rat.cast_mul, Rat.cast_div, Rat.cast_add]
  change (∑ u ∈ off (image r {2,3}) z, (B.map r).eval p u) = _
  rw [image_insert, image_singleton, sum_off_insert (by simp [hr.ne (show (2:R) ≠ 3 by decide)]),
    offBit e]
  have se (f : Fin (c (r 2)) → ℝ) : ∑ x, f x = f ((e 2).symm 0) + f ((e 2).symm 1) := by
    rw [← Equiv.sum_comp (e 2).symm f, Fin.sum_univ_two]
  have up (a b : Bit) : Function.update (Function.update (fun _ : R => (0:Bit)) 3 b) 2 a =
      ![0,0,a,b] := by funext i; fin_cases i <;> rfl
  simp only [se, hB, read_up hr, hz, up, value, Rat.cast_add]

/- A wire is a nonempty path with only hidden internal nodes. D and H are
respectively the directed and shared-source relations on roles. For each hidden
node, allocate a slot for every role and every independent shared bit. Distinct
signals can then traverse overlapping paths, even with coincident sources. -/
def Hidden (r : R → Fin n) (u : Fin n) : Prop := ∀ i, u ≠ r i

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
  | edge {v} : u ∈ G v → Wire G r u v
  | next {v w} : Wire G r u v → Hidden r v → v ∈ G w → Wire G r u w

def D (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := Wire G r (r i) (r j)
def H (G : Graph (Fin n)) (r : R → Fin n) (i j : R) :=
  ∃ u, Hidden r u ∧ Wire G r u (r i) ∧ Wire G r u (r j)

lemma H.flip {i j} (h : H G r i j) : H G r j i := by
  obtain ⟨u, a, b, d⟩ := h
  exact ⟨u, a, d, b⟩

lemma Wire.lt {u v} (w : Wire G r u v) {m : Fin n → ℕ}
    (hm : ∀ i, ∀ j ∈ G i, m j < m i) : m u < m v := by
  induction w with
  | edge e => exact hm _ _ e
  | next _ _ e ih => exact lt_trans ih (hm _ _ e)

lemma D.asymm (ag : Acyclic G) {i j} (h : D G r i j) : ¬ D G r j i := by
  obtain ⟨m, hm⟩ := ag
  exact fun h' => lt_asymm (Wire.lt h hm) (Wire.lt h' hm)

lemma cases_node (r : R → Fin n) (v : Fin n) : Hidden r v ∨ ∃ i, v = r i := by
  by_cases h : Hidden r v
  · exact .inl h
  · simp only [Hidden, not_forall, ne_eq, not_not] at h
    exact .inr h

abbrev Slot (k : ℕ) := R ⊕ Fin k
abbrev Pack (k : ℕ) := Slot k → Bit

structure Net (G : Graph (Fin n)) (r : R → Fin n) (k : ℕ) where
  inj : Function.Injective r
  dag : Acyclic G
  src : Fin k → Fin n
  hid : ∀ l, Hidden r (src l)

namespace Net
variable (N : Net G r k)

def origin (s : Slot k) := Sum.elim r N.src s
def msg (x : X) (w : Vec k) : Pack k := Sum.elim x w

open Classical in
def size (r : R → Fin n) (k : ℕ) (i : Fin n) := if Hidden r i then Fintype.card (Pack k) else 2
abbrev Z (r : R → Fin n) (k : ℕ) := State (size r k)

def ob (i : R) : Fin (size r k (r i)) ≃ Bit :=
  finCongr (by simp [size, show ¬Hidden r (r i) from fun h => h i rfl])
def enc (i : Fin n) (h : Hidden r i) : Fin (size r k i) ≃ Pack k :=
  (finCongr (by simp [size, h] : size r k i = Fintype.card (Pack k))).trans
    (Fintype.equivFin _).symm

def who (v : Fin n) (hv : ¬Hidden r v) := ((cases_node r v).resolve_left hv).choose
lemma who_eq (v : Fin n) (hv : ¬Hidden r v) : v = r (who v hv) :=
  ((cases_node r v).resolve_left hv).choose_spec
lemma who_role (hr : Function.Injective r) (i : R) (h : ¬Hidden r (r i)) :
    who (r i) h = i := (hr (who_eq _ h)).symm

def castOb (v : Fin n) (h : ¬Hidden r v) : Fin (size r k v) ≃ Bit :=
  finCongr (by simp [size, h])

open Classical in
def get (z : Z r k) (v : Fin n) (s : Slot k) : Bit :=
  if h : Hidden r v then enc v h (z v) s else castOb v h (z v)

lemma get_r (z : Z r k) (i : R) (s : Slot k) :
    get z (r i) s = readX ob z i := by
  unfold get
  rw [dite_eq_right (show ¬Hidden r (r i) from fun h => h i rfl)]
  rfl

lemma get_h (z : Z r k) (i : Fin n) (h : Hidden r i) (s : Slot k) :
    get z i s = enc i h (z i) s := by simp [get,h]

open Classical in
def fields (x : X) (w : Vec k) (v : Fin n) (s : Slot k) : Bit :=
  if v = N.origin s ∨ Wire G r (N.origin s) v then msg x w s else 0

open Classical in
def extend (x : X) (w : Vec k) : Z r k := fun v =>
  if h : Hidden r v then (enc v h).symm (N.fields x w v)
  else (castOb v h).symm (x (who v h))

lemma read_ext (x : X) (w : Vec k) : readX ob (N.extend x w) = x := by
  funext i
  have h : ¬Hidden r (r i) := fun h => h i rfl
  unfold readX extend
  rw [dite_eq_right h, who_role N.inj]
  exact (ob i).apply_symm_apply _

lemma fields_ext (x : X) (w : Vec k) (v) (h : Hidden r v) :
    enc v h (N.extend x w v) = N.fields x w v := by
  simp [extend,h]

def seeds (z : Z r k) : Vec k := fun l => get z (N.src l) (.inr l)

lemma seed_ext (x : X) (w : Vec k) : N.seeds (N.extend x w) = w := by
  funext l
  unfold seeds
  rw [get_h _ _ (N.hid l), fields_ext]
  simp [fields,origin,msg]

lemma ext_inj : Function.Injective (fun p : X × Vec k => N.extend p.1 p.2) := by
  intro a b e
  exact Prod.ext (by simpa only [read_ext] using congrArg (readX ob) e)
    (by simpa only [seed_ext] using congrArg N.seeds e)

lemma last_step {u v} (w : Wire G r u v) :
    ∃ a ∈ G v, a = u ∨ Hidden r a ∧ Wire G r u a := by
  cases w with
  | edge h => exact ⟨_,h,.inl rfl⟩
  | next h a b => exact ⟨_,b,.inr ⟨a,h⟩⟩

open Classical in
def input (z : Z r k) (v : Fin n) (s : Slot k) :=
  if h : Wire G r (N.origin s) v then get z (last_step h).choose s else 0

lemma input_local (v : Fin n) (z u : Z r k) (h : ∀ j ∈ G v, z j = u j) :
    N.input z v = N.input u v := by
  funext s
  unfold input
  split
  next hw =>
    unfold get
    rw [h _ (last_step hw).choose_spec.1]
  · rfl

lemma input_ext (x : X) (w : Vec k) (v : Fin n) (s : Slot k)
    (hw : Wire G r (N.origin s) v) :
    N.input (N.extend x w) v s = msg x w s := by
  unfold input
  rw [dite_eq_left hw]
  rcases (last_step hw).choose_spec.2 with h|⟨h,e⟩
  · rw [h]
    cases s with
    | inl i =>
      change get _ (r i) _ = _
      rw [get_r, read_ext]; rfl
    | inr l => exact congrFun (N.seed_ext x w) l
  · rw [get_h _ _ h, fields_ext]
    simp [fields, e]

/- Realize a local table on the roles. At hidden nodes a slot either generates
a fair bit at its source, copies an arriving signal, or holds zero. Acyclicity
makes the entire hidden assignment unique given the sources and role values. -/
def Respects (K : Table k) : Prop :=
  ∀ (i : R) (x x' : X) (w w' : Vec k),
    (∀ j, D G r j i → x j = x' j) →
    (∀ l, Wire G r (N.src l) (r i) → w l = w' l) → K i x w = K i x' w'

def coin (v : Fin n) (p : Pack k) (s : Slot k) (b : Bit) : ℝ :=
  if v = N.origin s then 1/2 else if p s = b then 1 else 0

open Classical in
def law (K : Table k) : CPT (size r k) := fun v z b =>
  if h : Hidden r v then ∏ s, N.coin v (N.input z v) s (enc v h b s)
  else (K (who v h) (fun j => N.input z v (.inl j)) (fun l => N.input z v (.inr l))
    (castOb v h b) : ℝ)

lemma law_h (K : Table k) (v : Fin n) (h : Hidden r v) (z : Z r k) (b) :
    N.law K v z b = ∏ s, N.coin v (N.input z v) s (enc v h b s) := by simp [law,h]

lemma law_r (K : Table k) (i : R) (z : Z r k) (b) :
    N.law K (r i) z b =
      (K i (fun j => N.input z (r i) (.inl j)) (fun l => N.input z (r i) (.inr l))
        (ob i b) : ℝ) := by
  unfold law
  rw [dite_eq_right (show ¬Hidden r (r i) from fun h => h i rfl), who_role N.inj]
  rfl

lemma law_local (K : Table k) (v : Fin n) (z u : Z r k) (h : ∀ j ∈ G v, z j = u j) :
    N.law K v z = N.law K v u := by
  funext b
  simp only [law, input_local N v z u h]

lemma law_norm (K : Table k) (hn : ∀ i x w, K i x w 0 + K i x w 1 = 1)
    (v : Fin n) (z : Z r k) : ∑ b, N.law K v z b = 1 := by
  rcases cases_node r v with h|⟨i,rfl⟩
  · rw [← Equiv.sum_comp (enc _ h).symm]
    simp only [law_h N K v h, Equiv.apply_symm_apply]
    rw [← Fintype.prod_sum (N.coin v (N.input z v))]
    refine prod_eq_one fun s _ => ?_
    unfold coin
    by_cases he : v = N.origin s
    · norm_num [he, Fin.sum_univ_two]
    · simp [he]
  · rw [← Equiv.sum_comp (ob i).symm, Fin.sum_univ_two]
    simp only [law_r, Equiv.apply_symm_apply, ← Rat.cast_add, hn, Rat.cast_one]

lemma law_nonneg (K : Table k) (hn : ∀ i x w b, 0 ≤ K i x w b)
    (v : Fin n) (z : Z r k) (b) : 0 ≤ N.law K v z b := by
  rcases cases_node r v with h|⟨i,rfl⟩
  · rw [law_h _ _ _ h]
    exact prod_nonneg fun s _ => by unfold coin; split_ifs <;> norm_num
  · rw [law_r]
    exact_mod_cast hn _ _ _ _

variable {K : Table k}

lemma roleMass (hl : N.Respects K) (x : X) (w : Vec k) (i : R) :
    N.law K (r i) (N.extend x w) (N.extend x w (r i)) = (K i x w (x i) : ℝ) := by
  rw [law_r, hl i _ x _ w (fun j h => N.input_ext x w (r i) (.inl j) h)
      (fun l h => N.input_ext x w (r i) (.inr l) h)]
  rw [show ob i (N.extend x w (r i)) = x i from congrFun (N.read_ext x w) i]

lemma coin_ext (x : X) (w : Vec k) (v : Fin n) (h : Hidden r v) (s : Slot k) :
    N.coin v (N.input (N.extend x w) v) s (enc v h (N.extend x w v) s) =
    if v = N.origin s then 1/2 else 1 := by
  rw [fields_ext]
  unfold coin
  by_cases e : v = N.origin s
  · simp [e]
  · by_cases hw : Wire G r (N.origin s) v
    · simp [e, fields, hw, input_ext N x w v s hw]
    · simp [e, fields, hw, input]

def rest (r : R → Fin n) := univ \ univ.image r
lemma rest_iff {v : Fin n} : v ∈ rest r ↔ Hidden r v := by
  simp [rest, Hidden, eq_comm]

def hiddenMass (K : Table k) (z : Z r k) := ∏ v ∈ rest r, N.law K v z (z v)

lemma mass_ext (K : Table k) (x : X) (w : Vec k) :
    N.hiddenMass K (N.extend x w) = (1/2:ℝ)^k := by
  unfold hiddenMass
  have e : ∀ v ∈ rest r, N.law K v (N.extend x w) (N.extend x w v) =
      ∏ s, if v = N.origin s then (1/2:ℝ) else 1 := by
    intro v h
    rw [law_h _ _ _ (rest_iff.mp h)]
    exact prod_congr rfl fun s _ => N.coin_ext x w v _ s
  rw [prod_congr rfl e, Finset.prod_comm, Fintype.prod_sum_type]
  simp only [origin, Sum.elim_inl, Sum.elim_inr]
  have nh (i : R) : ¬Hidden r (r i) := fun h => h i rfl
  simp [nh, rest_iff, N.hid]

lemma support (K : Table k) (z : Z r k) (hz : N.hiddenMass K z ≠ 0) :
    z = N.extend (readX ob z) (N.seeds z) := by
  let u := N.extend (readX ob z) (N.seeds z)
  obtain ⟨m, hm⟩ := N.dag
  funext v
  induction v using (measure m).wf.induction with
  | h v ih =>
    rcases cases_node r v with h|⟨i,rfl⟩
    · apply (enc v h).injective
      funext s
      have ha := prod_ne_zero_iff.mp hz v (rest_iff.mpr h)
      rw [law_h _ _ _ h] at ha
      have hb := prod_ne_zero_iff.mp ha s (mem_univ s)
      have hc := N.coin_ext (readX ob z) (N.seeds z) v h s
      have hi : N.input z v = N.input u v := N.input_local v z u fun j hj => ih j (hm _ _ hj)
      by_cases he : v = N.origin s
      · rw [fields_ext]
        simp only [fields, he, true_or, ite_true]
        cases s with
        | inl i => exact (h i he).elim
        | inr l =>
          change v = N.src l at he
          subst v
          exact (get_h z _ h _).symm
      · unfold coin at hb hc
        rw [ite_eq_right he, hi] at hb
        rw [ite_eq_right he, ite_eq_right he] at hc
        split at hb <;> [skip; contradiction]
        split at hc <;> [skip; norm_num at hc]
        exact Eq.trans (by symm; assumption) (by assumption)
    · apply (ob i).injective
      exact (congrFun (N.read_ext (readX ob z) (N.seeds z)) i).symm

/- Sum over the support and separate the product at the four role nodes.
Intervention drops only the treatment factor. The shared bits retain their
weight of 2^(-k) under both laws. -/
lemma collapse (K : Table k) (f : Z r k → ℝ)
    (hf : ∀ z, N.hiddenMass K z = 0 → f z = 0) :
    ∑ z, f z = ∑ x, ∑ w, f (N.extend x w) := by
  let g : X × Vec k → Z r k := fun p => N.extend p.1 p.2
  rw [← sum_subset (subset_univ (univ.image g)) (f := f) (by
    intro z _ h
    apply hf
    by_contra hh
    exact h (mem_image.mpr ⟨(readX ob z, N.seeds z), mem_univ _, (N.support K z hh).symm⟩)),
    sum_image N.ext_inj.injOn, Fintype.sum_prod_type]

lemma splitLaw (K : Table k) (z : Z r k) (f : Fin n → ℝ)
    (hf : ∀ i ∈ rest r, f i = N.law K i z (z i)) :
    ∏ i, f i = N.hiddenMass K z * (f (r 0) * f (r 1) * f (r 2) * f (r 3)) := by
  rw [← prod_sdiff (subset_univ (univ.image r)), prod_image N.inj.injOn, Fin.prod_univ_four]
  exact congrArg (· * _) (prod_congr rfl hf)

lemma joint_split (K : Table k) (z : Z r k) :
    joint0 (N.law K) z = N.hiddenMass K z *
      (N.law K (r 0) z (z (r 0)) * N.law K (r 1) z (z (r 1)) *
      N.law K (r 2) z (z (r 2)) * N.law K (r 3) z (z (r 3))) :=
  N.splitLaw K z (fun i => N.law K i z (z i)) (fun _ _ => rfl)

lemma cut_split (K : Table k) (z : Z r k) :
    cut0 (N.law K) (r 0) z = N.hiddenMass K z *
      (N.law K (r 1) z (z (r 1)) * N.law K (r 2) z (z (r 2)) * N.law K (r 3) z (z (r 3))) := by
  let f := fun i => if i = r 0 then (1:ℝ) else N.law K i z (z i)
  have e : cut0 (N.law K) (r 0) z = ∏ i, f i := by
    unfold cut0
    rw [← prod_sdiff (subset_univ {r 0}), prod_singleton, show f (r 0) = 1 by simp [f], mul_one]
    refine prod_congr rfl fun i hi => ?_
    simp [f, show i ≠ r 0 by simpa using hi]
  rw [e, N.splitLaw K z f (fun i hi => ite_eq_right (rest_iff.mp hi 0))]
  simp [f, N.inj.eq_iff]

lemma marginal_obs (hl : N.Respects K) (x : X) :
    (∑ z, if readX ob z = x then joint0 (N.law K) z else 0) = (obs K x : ℝ) := by
  rw [N.collapse K _ (by intro z h; simp [joint_split, h]),
    sum_eq_single_of_mem x (mem_univ _) (by intro y _ hy; simp [read_ext, hy])]
  simp [obs, cube_sum, joint_split, roleMass N hl, read_ext, mass_ext]

lemma eff_target (hl : N.Respects K) (z : Z r k) (hz : readX ob z = fun _ => 0) :
    eff0 (N.law K) (r 0) (r 1) z = (target K : ℝ) := by
  unfold eff0 target
  rw [N.collapse K _ (by intro u h; simp [cut_split,h]), cube_sum, Rat.cast_sum]
  refine sum_congr rfl fun x _ => ?_
  have eq (w : Vec k) (i : R) : N.extend x w (r i) = z (r i) ↔ x i = 0 := by
    rw [← (ob i).injective.eq_iff]
    change readX ob _ i = readX ob _ i ↔ _
    rw [read_ext, hz]
  simp only [eq]
  split_ifs <;> simp [cube_sum, cut_split, roleMass N hl, mass_ext]

lemma exclude (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (K : Table k)
    (hl : N.Respects K) (hn : ∀ i x w, K i x w 0 + K i x w 1 = 1)
    (h0 : ∀ i x w b, 0 ≤ K i x w b) (hp : ∀ x, 0 < obs K x)
    (hne : value (obs K) ≠ target K) : False := by
  let z := N.extend (fun _ => 0) (fun _ => 0)
  have hz : readX ob z = fun _ => 0 := N.read_ext _ _
  have hm := marginal _ _ _ (N.marginal_obs hl)
  have h := atLimit hv (N.law K) (N.law_local K) (N.law_norm K hn) (N.law_nonneg K h0)
    (fun S u => by rw [hm]; exact pm_pos _ hp _ _) z
  rw [calcF N.inj _ _ _ hm _ hz, N.eff_target hl _ hz] at h
  exact hne (by exact_mod_cast h)

end Net

/- Small binary kernels for the obstructions. Each check below supplies
the routing, verifies locality, then checks normalization, nonnegativity,
full support on the roles, and the rational inequality by kernel reduction. -/
def det (b : Bit) : Bit → ℚ := fun v => if b = v then 1 else 0
def interact (a b : Bit) : Bit → ℚ := if b = 0 then copyB a else fair
def blend (a b : Bit) : Bit → ℚ :=
  fun v => ((if a = v then 5/6 else 1/6) + (if b = v then 5/6 else 1/6))/2

structure Test (G : Graph (Fin n)) (r : R → Fin n) : Prop where
  dag : Acyclic G
  inj : Function.Injective r
  valid : Formula.ValidAll G (F.map r) (r 0) (r 1)
namespace Test
variable (s : Test G r)
include s

/- E describes an arrowhead at the second endpoint. For each obstruction
with this choice, the D and H variants use respectively a role value and
a shared bit. These are local patterns in a DAG of arbitrary size. -/
def E (G : Graph (Fin n)) (r : R → Fin n) (i j : R) := D G r i j ∨ H G r i j

lemma reverseD (h0 : D G r 1 0) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![copyB (x 1), fair, fair, fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dx 1 h0]
    · rfl
    · rfl
    · rfl
  all_goals unfold K; decide +kernel

lemma reverseH (h0 : H G r 1 0) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i _ w =>
    (![copyB (w 0), det (w 0), fair, fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 c0]
    · simp [K, dw 0 b0]
    · rfl
    · rfl
  all_goals unfold K; decide +kernel

lemma reverse (h0 : E G r 1 0) : False := by
  rcases h0 with h0|h0
  · exact s.reverseD h0
  · exact s.reverseH h0

lemma coll2DD (h0 : D G r 0 2) (h1 : D G r 1 2) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, fair, interact (x 0) (x 1), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · rfl
    · simp [K, dx 0 h0, dx 1 h1]
    · rfl
  all_goals unfold K; decide +kernel

lemma coll2DH (h0 : D G r 0 2) (h1 : H G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, det (w 0), interact (x 0) (w 0), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dw 0 b0]
    · simp [K, dx 0 h0, dw 0 c0]
    · rfl
  all_goals unfold K; decide +kernel

lemma coll2HD (h0 : H G r 0 2) (h1 : D G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![det (w 0), fair, interact (w 0) (x 1), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · rfl
    · simp [K, dw 0 c0, dx 1 h1]
    · rfl
  all_goals unfold K; decide +kernel

lemma coll2HH (h0 : H G r 0 2) (h1 : H G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i _ w =>
    (![det (w 0), det (w 1), interact (w 0) (w 1), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dw 1 b1]
    · simp [K, dw 0 c0, dw 1 c1]
    · rfl
  all_goals unfold K; decide +kernel

lemma coll2 (h0 : E G r 0 2) (h1 : E G r 1 2) : False := by
  rcases h0 with h0|h0
  all_goals rcases h1 with h1|h1
  · exact s.coll2DD h0 h1
  · exact s.coll2DH h0 h1
  · exact s.coll2HD h0 h1
  · exact s.coll2HH h0 h1

lemma double2DD (h0 : D G r 0 2) (h1 : H G r 2 3) (h2 : D G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, fair, det ((x 0) + (w 0)), interact (w 0) (x 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · rfl
    · simp [K, dx 0 h0, dw 0 b0]
    · simp [K, dw 0 c0, dx 1 h2]
  all_goals unfold K; decide +kernel

lemma double2DH (h0 : D G r 0 2) (h1 : H G r 2 3) (h2 : H G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  obtain ⟨u1,a1,b1,c1⟩ := h2
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![fair, det (w 1), det ((x 0) + (w 0)), interact (w 0) (w 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dw 1 b1]
    · simp [K, dx 0 h0, dw 0 b0]
    · simp [K, dw 0 c0, dw 1 c1]
  all_goals unfold K; decide +kernel

lemma double2HD (h0 : H G r 0 2) (h1 : H G r 2 3) (h2 : D G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![det (w 0), fair, det ((w 0) + (w 1)), interact (w 1) (x 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · rfl
    · simp [K, dw 0 c0, dw 1 b1]
    · simp [K, dw 1 c1, dx 1 h2]
  all_goals unfold K; decide +kernel

lemma double2HH (h0 : H G r 0 2) (h1 : H G r 2 3) (h2 : H G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  obtain ⟨u2,a2,b2,c2⟩ := h2
  let N : Net G r 3 := ⟨s.inj, s.dag, ![u0,u1,u2], by
    intro i; fin_cases i
    · exact a0
    · exact a1
    · exact a2⟩
  let K : Table 3 := fun i _ w =>
    (![det (w 0), det (w 2), det ((w 0) + (w 1)), interact (w 1) (w 2)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dw 2 b2]
    · simp [K, dw 0 c0, dw 1 b1]
    · simp [K, dw 1 c1, dw 2 c2]
  all_goals unfold K; decide +kernel

lemma double2 (h0 : E G r 0 2) (h1 : H G r 2 3) (h2 : E G r 1 3) : False := by
  rcases h0 with h0|h0
  all_goals rcases h2 with h2|h2
  · exact s.double2DD h0 h1 h2
  · exact s.double2DH h0 h1 h2
  · exact s.double2HD h0 h1 h2
  · exact s.double2HH h0 h1 h2

lemma med2 (h0 : D G r 0 2) (h1 : D G r 2 1) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 2), copyB (x 0), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 2 h1]
    · simp [K, dx 0 h0]
    · rfl
  all_goals unfold K; decide +kernel

lemma long2 (h0 : D G r 0 2) (h1 : D G r 2 3) (h2 : D G r 3 1) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 3), copyB (x 0), copyB (x 2)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 3 h2]
    · simp [K, dx 0 h0]
    · simp [K, dx 2 h1]
  all_goals unfold K; decide +kernel

lemma coll3DD (h0 : D G r 0 3) (h1 : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, fair, fair, interact (x 0) (x 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · rfl
    · rfl
    · simp [K, dx 0 h0, dx 1 h1]
  all_goals unfold K; decide +kernel

lemma coll3DH (h0 : D G r 0 3) (h1 : H G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, det (w 0), fair, interact (x 0) (w 0)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dw 0 b0]
    · rfl
    · simp [K, dx 0 h0, dw 0 c0]
  all_goals unfold K; decide +kernel

lemma coll3HD (h0 : H G r 0 3) (h1 : D G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![det (w 0), fair, fair, interact (w 0) (x 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · rfl
    · rfl
    · simp [K, dw 0 c0, dx 1 h1]
  all_goals unfold K; decide +kernel

lemma coll3HH (h0 : H G r 0 3) (h1 : H G r 1 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i _ w =>
    (![det (w 0), det (w 1), fair, interact (w 0) (w 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dw 1 b1]
    · rfl
    · simp [K, dw 0 c0, dw 1 c1]
  all_goals unfold K; decide +kernel

lemma coll3 (h0 : E G r 0 3) (h1 : E G r 1 3) : False := by
  rcases h0 with h0|h0
  all_goals rcases h1 with h1|h1
  · exact s.coll3DD h0 h1
  · exact s.coll3DH h0 h1
  · exact s.coll3HD h0 h1
  · exact s.coll3HH h0 h1

lemma double3DD (h0 : D G r 0 3) (h1 : H G r 3 2) (h2 : D G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, fair, interact (w 0) (x 1), det ((x 0) + (w 0))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · rfl
    · simp [K, dw 0 c0, dx 1 h2]
    · simp [K, dx 0 h0, dw 0 b0]
  all_goals unfold K; decide +kernel

lemma double3DH (h0 : D G r 0 3) (h1 : H G r 3 2) (h2 : H G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  obtain ⟨u1,a1,b1,c1⟩ := h2
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![fair, det (w 1), interact (w 0) (w 1), det ((x 0) + (w 0))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dw 1 b1]
    · simp [K, dw 0 c0, dw 1 c1]
    · simp [K, dx 0 h0, dw 0 b0]
  all_goals unfold K; decide +kernel

lemma double3HD (h0 : H G r 0 3) (h1 : H G r 3 2) (h2 : D G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![det (w 0), fair, interact (w 1) (x 1), det ((w 0) + (w 1))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · rfl
    · simp [K, dw 1 c1, dx 1 h2]
    · simp [K, dw 0 c0, dw 1 b1]
  all_goals unfold K; decide +kernel

lemma double3HH (h0 : H G r 0 3) (h1 : H G r 3 2) (h2 : H G r 1 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h0
  obtain ⟨u1,a1,b1,c1⟩ := h1
  obtain ⟨u2,a2,b2,c2⟩ := h2
  let N : Net G r 3 := ⟨s.inj, s.dag, ![u0,u1,u2], by
    intro i; fin_cases i
    · exact a0
    · exact a1
    · exact a2⟩
  let K : Table 3 := fun i _ w =>
    (![det (w 0), det (w 2), interact (w 1) (w 2), det ((w 0) + (w 1))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dw 2 b2]
    · simp [K, dw 1 c1, dw 2 c2]
    · simp [K, dw 0 c0, dw 1 b1]
  all_goals unfold K; decide +kernel

lemma double3 (h0 : E G r 0 3) (h1 : H G r 3 2) (h2 : E G r 1 2) : False := by
  rcases h0 with h0|h0
  all_goals rcases h2 with h2|h2
  · exact s.double3DD h0 h1 h2
  · exact s.double3DH h0 h1 h2
  · exact s.double3HD h0 h1 h2
  · exact s.double3HH h0 h1 h2

lemma med3 (h0 : D G r 0 3) (h1 : D G r 3 1) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 3), fair, copyB (x 0)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 3 h1]
    · rfl
    · simp [K, dx 0 h0]
  all_goals unfold K; decide +kernel

lemma long3 (h0 : D G r 0 3) (h1 : D G r 3 2) (h2 : D G r 2 1) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 2), copyB (x 3), copyB (x 0)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 2 h2]
    · simp [K, dx 3 h1]
    · simp [K, dx 0 h0]
  all_goals unfold K; decide +kernel

lemma toAD (h0 : D G r 0 1) (h1 : D G r 0 2) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 0), copyB (x 0), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0]
    · simp [K, dx 0 h1]
    · rfl
  all_goals unfold K; decide +kernel

lemma toAH (h0 : D G r 0 1) (h1 : H G r 0 2) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![det (w 0), copyB (x 0), copyB (w 0), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dx 0 h0]
    · simp [K, dw 0 c0]
    · rfl
  all_goals unfold K; decide +kernel

lemma toA (h0 : D G r 0 1) (h1 : E G r 0 2) : False := by
  rcases h1 with h1|h1
  · exact s.toAD h0 h1
  · exact s.toAH h0 h1

lemma fromA (h0 : D G r 0 1) (h1 : D G r 2 0) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![copyB (x 2), copyB (x 0), fair, fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dx 2 h1]
    · simp [K, dx 0 h0]
    · rfl
    · rfl
  all_goals unfold K; decide +kernel

lemma meetBDD (h0 : D G r 0 1) (h1 : D G r 0 3) (h2 : D G r 2 3) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 0), fair, copyB ((x 0) + (x 2))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0]
    · rfl
    · simp [K, dx 0 h1, dx 2 h2]
  all_goals unfold K; decide +kernel

lemma meetBDH (h0 : D G r 0 1) (h1 : D G r 0 3) (h2 : H G r 2 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h2
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, copyB (x 0), det (w 0), copyB ((x 0) + (w 0))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0]
    · simp [K, dw 0 b0]
    · simp [K, dx 0 h1, dw 0 c0]
  all_goals unfold K; decide +kernel

lemma meetBHD (h0 : D G r 0 1) (h1 : H G r 0 3) (h2 : D G r 2 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![det (w 0), copyB (x 0), fair, copyB ((w 0) + (x 2))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dx 0 h0]
    · rfl
    · simp [K, dw 0 c0, dx 2 h2]
  all_goals unfold K; decide +kernel

lemma meetBHH (h0 : D G r 0 1) (h1 : H G r 0 3) (h2 : H G r 2 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  obtain ⟨u1,a1,b1,c1⟩ := h2
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![det (w 0), copyB (x 0), det (w 1), copyB ((w 0) + (w 1))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · simp [K, dw 0 b0]
    · simp [K, dx 0 h0]
    · simp [K, dw 1 b1]
    · simp [K, dw 0 c0, dw 1 c1]
  all_goals unfold K; decide +kernel

lemma meetB (h0 : D G r 0 1) (h1 : E G r 0 3) (h2 : E G r 2 3) : False := by
  rcases h1 with h1|h1
  all_goals rcases h2 with h2|h2
  · exact s.meetBDD h0 h1 h2
  · exact s.meetBDH h0 h1 h2
  · exact s.meetBHD h0 h1 h2
  · exact s.meetBHH h0 h1 h2

lemma intoYD (h0 : D G r 0 1) (h1 : D G r 2 1) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, blend (x 0) (x 2), fair, fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0, dx 2 h1]
    · rfl
    · rfl
  all_goals unfold K; decide +kernel

lemma intoYH (h0 : D G r 0 1) (h1 : H G r 2 1) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, blend (x 0) (w 0), det (w 0), fair] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0, dw 0 c0]
    · simp [K, dw 0 b0]
    · rfl
  all_goals unfold K; decide +kernel

lemma intoY (h0 : D G r 0 1) (h1 : E G r 2 1) : False := by
  rcases h1 with h1|h1
  · exact s.intoYD h0 h1
  · exact s.intoYH h0 h1

lemma sharedBD (h0 : D G r 0 1) (h1 : H G r 1 3) (h2 : D G r 2 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  let N : Net G r 1 := ⟨s.inj, s.dag, ![u0], by
    intro i; fin_cases i
    · exact a0⟩
  let K : Table 1 := fun i x w =>
    (![fair, blend (x 0) (w 0), fair, det ((w 0) + (x 2))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0, dw 0 b0]
    · rfl
    · simp [K, dw 0 c0, dx 2 h2]
  all_goals unfold K; decide +kernel

lemma sharedBH (h0 : D G r 0 1) (h1 : H G r 1 3) (h2 : H G r 2 3) : False := by
  obtain ⟨u0,a0,b0,c0⟩ := h1
  obtain ⟨u1,a1,b1,c1⟩ := h2
  let N : Net G r 2 := ⟨s.inj, s.dag, ![u0,u1], by
    intro i; fin_cases i
    · exact a0
    · exact a1⟩
  let K : Table 2 := fun i x w =>
    (![fair, blend (x 0) (w 0), det (w 1), det ((w 0) + (w 1))] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0, dw 0 b0]
    · simp [K, dw 1 b1]
    · simp [K, dw 0 c0, dw 1 c1]
  all_goals unfold K; decide +kernel

lemma sharedB (h0 : D G r 0 1) (h1 : H G r 1 3) (h2 : E G r 2 3) : False := by
  rcases h2 with h2|h2
  · exact s.sharedBD h0 h1 h2
  · exact s.sharedBH h0 h1 h2

lemma postB (h0 : D G r 0 1) (h1 : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 0), fair, copyB (x 1)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0]
    · rfl
    · simp [K, dx 1 h1]
  all_goals unfold K; decide +kernel

lemma postAB (h0 : D G r 0 1) (h1 : D G r 1 2) (h2 : D G r 2 3) : False := by
  let N : Net G r 0 := ⟨s.inj, s.dag, Fin.elim0, fun i => Fin.elim0 i⟩
  let K : Table 0 := fun i x _ =>
    (![fair, copyB (x 0), copyB (x 1), copyB (x 2)] : R → Bit → ℚ) i
  apply N.exclude s.valid K
  · intro i x y w v dx dw
    fin_cases i
    · rfl
    · simp [K, dx 0 h0]
    · simp [K, dx 1 h1]
    · simp [K, dx 2 h2]
  all_goals unfold K; decide +kernel

end Test

/- Graphical argument. Front associates a vertex with a role reached before
any other role. An ancestrally closed set of roles covers the relevant vertices
via this relation. A two-color assignment to the roles extends consistently to
these vertices when common sources have matching colors and each unconditioned
parent matches its child. The latter also handles moral edges at colliders. -/
lemma Wire.pre {u v j} (w : Wire G r v j) (hu : u ∈ G v) (hv : Hidden r v) :
    Wire G r u j := by
  induction w with
  | edge e => exact .next (.edge hu) hv e
  | next _ a b ih => exact .next ih a b

def Front (G : Graph (Fin n)) (r : R → Fin n) (v : Fin n) (i : R) :=
  v = r i ∨ Hidden r v ∧ Wire G r v (r i)

lemma Front.parent {v u i} (h : Front G r v i) (e : u ∈ G v) : Wire G r u (r i) := by
  rcases h with rfl|⟨a,w⟩
  · exact .edge e
  · exact w.pre e a

def ClosedR (G : Graph (Fin n)) (r : R → Fin n) (S : R → Prop) :=
  ∀ i j, D G r i j → S j → S i

lemma anc_cover {S : R → Prop} (cl : ClosedR G r S) {U : Finset (Fin n)}
    (init : ∀ v ∈ U, ∃ i, S i ∧ v = r i) :
    ∀ v ∈ ancestors G U, ∃ i, S i ∧ Front G r v i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero =>
    intro v hv
    obtain ⟨i,a,b⟩ := init v hv
    exact ⟨i,a,.inl b⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact ih _ h
    simp only [mem_filter] at h
    obtain ⟨u,hu,e⟩ := h.2
    obtain ⟨i,a,b⟩ := ih _ hu
    rcases cases_node r v with g|⟨j,rfl⟩
    · exact ⟨i,a,.inr ⟨g,b.parent e⟩⟩
    · exact ⟨j, cl j i (b.parent e) a, .inl rfl⟩

lemma Front.eq {i j} (hr : Function.Injective r) (h : Front G r (r i) j) : i = j := by
  rcases h with e|⟨a,_⟩
  · exact hr e
  · exact (a i rfl).elim

lemma nonanc {S : R → Prop} (hr : Function.Injective r) (cl : ClosedR G r S)
    {i j} (hi : ¬ S i) (hj : S j) : r i ∉ ancestors G {r j} := by
  intro h
  obtain ⟨l,al,bl⟩ := anc_cover cl (U := {r j}) (fun v hv =>
    ⟨j,hj,mem_singleton.mp hv⟩) _ h
  exact hi ((bl.eq hr).symm ▸ al)

structure Coloring (G : Graph (Fin n)) (r : R → Fin n) (S P : R → Prop)
    (Z : Finset (Fin n)) : Prop where
  inj : Function.Injective r
  cl : ClosedR G r S
  same : ∀ i j, H G r i j → S i → S j → (P i ↔ P j)
  along : ∀ i j, D G r i j → S j → r i ∉ Z → (P i ↔ P j)

namespace Coloring
variable {S P : R → Prop} {Z : Finset (Fin n)} (a : Coloring G r S P Z)

def color (G : Graph (Fin n)) (r : R → Fin n) (S P : R → Prop) (v : Fin n) :=
  ∃ i, S i ∧ Front G r v i ∧ P i

include a

lemma at_front {v i} (si : S i) (f : Front G r v i) :
    color G r S P v ↔ P i := by
  refine ⟨?_, fun h => ⟨i,si,f,h⟩⟩
  rintro ⟨j,sj,g,p⟩
  rcases f with rfl|⟨h,w⟩
  · exact (g.eq a.inj).symm ▸ p
  rcases g with e|⟨_,w'⟩
  · exact (h j e).elim
  exact (a.same j i ⟨_,h,w',w⟩ sj si).mp p

lemma across {v u} (e : u ∈ G v) (hu : u ∉ Z) (hv : ∃ i, S i ∧ Front G r v i) :
    color G r S P u ↔ color G r S P v := by
  obtain ⟨i,si,f⟩ := hv
  rw [a.at_front si f]
  rcases cases_node r u with h|⟨j,rfl⟩
  · exact a.at_front si (.inr ⟨h,f.parent e⟩)
  · have d : D G r j i := f.parent e
    exact (a.at_front (a.cl _ _ d si) (.inl rfl)).trans (a.along _ _ d si hu)

lemma moral {U : Finset (Fin n)} (init : ∀ v ∈ U, ∃ i, S i ∧ v = r i)
    {v u} (adj : moralAdj G (ancestors G U) v u) (hv : v ∉ Z) (hu : u ∉ Z) :
    color G r S P v ↔ color G r S P u := by
  have cover := anc_cover a.cl init
  rcases adj with ⟨av,au,e|e|⟨w,aw,b,d⟩⟩
  · exact (a.across e hu (cover _ av)).symm
  · exact a.across e hv (cover _ au)
  · exact (a.across b hv (cover _ aw)).trans (a.across d hu (cover _ aw)).symm

lemma separate {i j} (si : S i) (sj : S j)
    (sz : ∀ v ∈ Z, ∃ l, S l ∧ v = r l) (pp : ¬ (P i ↔ P j)) :
    DSepDir G {r i} {r j} Z := by
  let U := ({r i} ∪ {r j} ∪ Z : Finset (Fin n))
  have init : ∀ v ∈ U, ∃ l, S l ∧ v = r l := by
    intro v h
    rcases mem_union.mp h with h|h
    · rcases mem_union.mp h with h|h
      · exact ⟨i,si,mem_singleton.mp h⟩
      · exact ⟨j,sj,mem_singleton.mp h⟩
    · exact sz v h
  have inv (m : ℕ) : ∀ v ∈ (addNeighbours G (ancestors G U) Z)^[m] ({r i} \ Z),
      v ∉ Z ∧ (P i ↔ color G r S P v) := by
    induction m with
    | zero =>
      intro v hv
      obtain ⟨h,g⟩ := mem_sdiff.mp hv
      rw [mem_singleton] at h
      subst v
      exact ⟨g,(a.at_front si (.inl rfl)).symm⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨g,u,hu,e⟩ := h.2
      exact ⟨g,(ih _ hu).2.trans (a.moral init e (ih _ hu).1 g)⟩
  apply disjoint_left.mpr
  intro v hv h
  have e : v = r j := mem_singleton.mp (mem_sdiff.mp h).1
  subst v
  exact pp ((inv (Fintype.card (Fin n)) _ hv).2.trans (a.at_front sj (.inl rfl)))

lemma sep {i j} (si : S i) (sj : S j)
    (sz : ∀ v ∈ Z, ∃ l, S l ∧ v = r l) (pi : P i) (pj : ¬P j) :
    DSep G {r i} {r j} Z :=
  ⟨a.separate si sj sz (fun e => pj (e.mp pi)), a.separate sj si sz (fun e => pj (e.mpr pi))⟩

end Coloring

/- After deleting the outgoing arrows of T, every remaining wire is an
original wire whose starting point differs from T. -/
lemma Wire.underT {u v} (h : Wire (under G {r 0}) r u v) :
    Wire G r u v ∧ u ≠ r 0 := by
  induction h with
  | edge e =>
    obtain ⟨a,b⟩ := mem_sdiff.mp e
    exact ⟨.edge a, fun h => b (mem_singleton.mpr h)⟩
  | next _ a b ih => exact ⟨.next ih.1 a (mem_sdiff.mp b).1, ih.2⟩

lemma color_cut {S P : R → Prop} {Z : Finset (Fin n)}
    (hr : Function.Injective r)
    (cl : ∀ i j, i ≠ 0 → D G r i j → S j → S i)
    (same : ∀ i j, H G r i j → S i → S j → (P i ↔ P j))
    (along : ∀ i j, i ≠ 0 → D G r i j → S j → r i ∉ Z → (P i ↔ P j)) :
    Coloring (under G {r 0}) r S P Z := by
  refine ⟨hr, ?_, ?_, ?_⟩
  · intro i j h
    obtain ⟨e,a⟩ := Wire.underT h
    exact cl i j (fun h => a (congrArg r h)) e
  · rintro i j ⟨u,hu,ui,uj⟩
    exact same i j ⟨u,hu,ui.underT.1,uj.underT.1⟩
  · intro i j h
    obtain ⟨e,a⟩ := Wire.underT h
    exact along i j (fun h => a (congrArg r h)) e

lemma pair_cover {S : R → Prop} {i j : R} (si : S i) (sj : S j) :
    ∀ v ∈ ({r i,r j} : Finset (Fin n)), ∃ l, S l ∧ v = r l := by
  intro v h
  rcases mem_insert.mp h with e|e
  · exact ⟨i,si,e⟩
  · exact ⟨j,sj,mem_singleton.mp e⟩

lemma one_cover {S : R → Prop} {i : R} (si : S i) :
    ∀ v ∈ ({r i} : Finset (Fin n)), ∃ l, S l ∧ v = r l :=
  fun _ h => ⟨i, si, mem_singleton.mp h⟩

/- Without a direct projected T to Y wire, the chain obstructions rule out
ancestry. To separate T from Y given A and B, color the two conditioned roles
by whether they receive an arrowhead from T, possibly via a shared source
with the other conditioned role. -/
namespace Test
variable (s : Test G r)
include s

lemma noAnc (no : ¬D G r 0 1) : r 0 ∉ ancestors G {r 1} := by
  let S : R → Prop := ![False, True, D G r 2 1 ∨ D G r 2 3 ∧ D G r 3 1,
    D G r 3 1 ∨ D G r 3 2 ∧ D G r 2 1]
  have cl : ClosedR G r S := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [S]
    · exact no
    · exact fun h => ⟨s.med2 h, s.long2 h⟩
    · exact fun h => ⟨s.med3 h, s.long3 h⟩
    · exact Or.inl
    · exact fun h e => e.elim (fun x => .inr ⟨h,x⟩) (fun x => .inl x.2)
    · exact Or.inl
    · exact fun h e => e.elim (fun x => .inr ⟨h,x⟩) (fun x => .inl x.2)
  exact nonanc s.inj cl (by change ¬False; simp) (by trivial)

lemma noSep (no : ¬D G r 0 1) : DSep G {r 0} {r 1} {r 2, r 3} := by
  let P : R → Prop := ![True, False, E G r 0 2 ∨ H G r 2 3 ∧ E G r 0 3,
    E G r 0 3 ∨ H G r 2 3 ∧ E G r 0 2]
  have leftY (e : E G r 1 2) : ¬ E G r 0 2 ∧ (H G r 2 3 → ¬ E G r 0 3) :=
    ⟨fun t => s.coll2 t e, fun h t => s.double3 t h.flip e⟩
  have rightY (e : E G r 1 3) : ¬ E G r 0 3 ∧ (H G r 2 3 → ¬ E G r 0 2) :=
    ⟨fun t => s.coll3 t e, fun h t => s.double2 t h e⟩
  have a : Coloring G r (fun _ => True) P {r 2,r 3} := by
    refine ⟨s.inj, fun _ _ _ _ => trivial, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P]
      · exact fun h => s.reverse (.inr h.flip)
      · exact fun h => .inl (.inr h)
      · exact fun h => .inl (.inr h)
      · exact fun h => s.reverse (.inr h)
      · exact fun h => leftY (.inr h)
      · exact fun h => rightY (.inr h)
      · exact fun h => .inl (.inr h.flip)
      · exact fun h => leftY (.inr h.flip)
      · exact fun h => by simp [h, or_comm]
      · exact fun h => .inl (.inr h.flip)
      · exact fun h => rightY (.inr h.flip)
      · exact fun h => by simp [h.flip, or_comm]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P, s.inj.eq_iff]
      · exact no
      · exact fun h => .inl (.inl h)
      · exact fun h => .inl (.inl h)
      · exact s.reverseD
      · exact fun h => leftY (.inl h)
      · exact fun h => rightY (.inl h)
  exact a.sep trivial trivial (pair_cover trivial trivial) trivial (fun h => h)

/- When the T to Y wire is present, separate T from A given B and Y.
If there is no T to B wire, B is a non-descendant and suffices for adjustment. -/
lemma ta (d : D G r 0 1) : DSep G {r 0} {r 2} {r 3, r 1} := by
  let P : R → Prop := ![True, True, False, E G r 0 3 ∨ H G r 1 3]
  have out (e : E G r 2 3) : ¬ E G r 0 3 ∧ ¬ H G r 1 3 :=
    ⟨fun h => s.meetB d h e, fun h => s.sharedB d h e⟩
  have a : Coloring G r (fun _ => True) P {r 3, r 1} := by
    refine ⟨s.inj, fun _ _ _ _ => trivial, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P]
      · exact s.toAH d
      · exact fun h => .inl (.inr h)
      · exact fun h => s.intoYH d h.flip
      · exact Or.inr
      · exact fun h => s.toAH d h.flip
      · exact s.intoYH d
      · exact fun h => out (.inr h)
      · exact fun h => .inl (.inr h.flip)
      · exact fun h => .inr h.flip
      · exact fun h => out (.inr h.flip)
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P, s.inj.eq_iff]
      · exact s.toAD d
      · exact fun h => .inl (.inl h)
      · exact s.fromA d
      · exact s.intoYD d
      · exact fun h => out (.inl h)
  exact a.sep trivial trivial (pair_cover trivial trivial) trivial (fun h => h)

lemma noB (d : D G r 0 1) (nb : ¬D G r 0 3) : r 0 ∉ ancestors G {r 3} := by
  let S : R → Prop := ![False, False, D G r 2 3, True]
  have cl : ClosedR G r S := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [S]
    · exact fun h => (s.toAD d h).elim
    · exact nb
    · exact s.postAB d
    · exact s.postB d
  exact nonanc s.inj cl (fun h => h) trivial

lemma adjB (d : D G r 0 1) : DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  let P : R → Prop := ![True, False, False, H G r 0 3]
  have a : Coloring (under G {r 0}) r (fun _ => True) P {r 3} := by
    refine color_cut s.inj (fun _ _ _ _ _ => trivial) ?_ ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P]
      · exact fun h => s.reverseH h.flip
      · exact s.toAH d
      · exact s.reverseH
      · exact fun h e => s.coll3HH e h
      · exact fun h => s.toAH d h.flip
      · exact fun h e => s.meetBHH d e h
      · exact H.flip
      · exact fun h e => s.coll3HH e h.flip
      · exact fun h e => s.meetBHH d e h.flip
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P, s.inj.eq_iff]
      · exact s.reverseD
      · exact fun h e => s.coll3HD e h
      · exact s.fromA d
      · exact fun h e => s.meetBHD d e h
  exact a.sep trivial trivial (one_cover trivial) trivial (fun h => h)

/- With both outgoing wires, the restrictions allow A to be excluded from
the ancestral cover for Y versus B, and both A and B from the cover after
cutting the outgoing arrows of T. -/
lemma yb (d : D G r 0 1) (b : D G r 0 3) : DSep G {r 1} {r 3} {r 0} := by
  let S : R → Prop := ![True, True, False, True]
  let P : R → Prop := ![False, True, False, False]
  have a : Coloring G r S P {r 0} := by
    refine ⟨s.inj, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [S]
      · exact s.fromA d
      · exact s.intoYD d
      · exact s.meetBDD d b
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P,S]
      · exact fun h => s.reverseH h.flip
      · exact s.reverseH
      · exact s.coll3DH b
      · exact fun h => s.coll3DH b h.flip
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P,S,s.inj.eq_iff]
      · exact s.reverseD
      · exact s.postB d
      · exact s.intoYD d
      · exact s.med3 b
  exact a.sep trivial trivial (one_cover trivial) trivial (fun h => h)

lemma unadj (d : D G r 0 1) (b : D G r 0 3) : DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  let S : R → Prop := ![True, True, False, False]
  let P : R → Prop := ![True, False, False, False]
  have a : Coloring (under G {r 0}) r S P ∅ := by
    refine color_cut s.inj ?_ ?_ ?_
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [S]
      · exact s.fromA d
      · exact s.intoYD d
      · exact D.asymm s.dag b
      · exact s.med3 b
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P,S]
      · exact fun h => s.reverseH h.flip
      · exact s.reverseH
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [P,S]
      · exact s.reverseD
      · exact s.fromA d
      · exact D.asymm s.dag b
  exact a.sep trivial trivial (by simp) trivial (fun h => h)
end Test

theorem necessary : Formula.Necessary F C := by
  intro n G ag r hr hv
  have s : Test G r := ⟨ag,hr,hv⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_nil, roleSet_cons, insert_empty_eq, bar_empty,
    under_empty]
  by_cases d : D G r 0 1
  · left
    refine ⟨s.ta d, ?_⟩
    by_cases b : D G r 0 3
    · exact .inr ⟨s.yb d b,s.unadj d b⟩
    · exact .inl ⟨s.noB d b,s.adjB d⟩
  · exact .inr ⟨s.noAnc d,s.noSep d⟩
end


end IdTheory.Discovered.Shape56

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape56.F IdTheory.Discovered.Shape56.C :=
  IdTheory.Discovered.Shape56.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape56.F IdTheory.Discovered.Shape56.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape56.necessary

#print axioms IdTheory.Discovered.Shape56.necessary
