import IdTheory.DoCalculus
import PearlDoCalculus.DoCalc.Rules
open PearlDoCalculus DAG DAG.CausalModel DoCalculus DoCalc Finset
open scoped ENNReal
namespace IdTheory.Bridge
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] {G : Graph V}
variable {α : V → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]

def dag (h : Acyclic G) : DAG V where
  edge j i := j ∈ G i
  decEdge := by infer_instance
  rank := h.choose
  rank_strict_mono j i hj := h.choose_spec i j hj

variable (h : Acyclic G) (M : Model G α) (z : ∀ i, α i)

def model : (dag h).CausalModel α where
  fin := inferInstance
  deq := inferInstance
  kernel i a :=
    let x : ∀ j, α j := fun j => if hj : j ∈ (dag h).parents i then a ⟨j, hj⟩ else z j
    PMF.ofFintype (fun v => ENNReal.ofReal (M.cpt i x v)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => (M.pos i x v).le), M.norm,
        ENNReal.ofReal_one])

lemma factor (x : ∀ i, α i) (i : V) :
    kfac (model h M z) univ (valuesOn x univ) i = ENNReal.ofReal (M.cpt i x (x i)) := by
  rw [kfac_univ]
  simp only [model, PMF.ofFintype_apply]
  congr 1
  apply congrFun
  apply M.local_
  intro j hj
  have hm : j ∈ (dag h).parents i := DAG.mem_parents.mpr hj
  simp [hm, valuesOn, Assignment.restrict]

lemma positive : ∀ a, (model h M z).marginal (∅ : Finset V)ᶜ a ≠ 0 := by
  rw [compl_empty]
  intro a
  let x := fun i => a ⟨i, mem_univ i⟩
  apply marginal_ne_zero_of_kfac_ne_zero _ _ _ (valuesOn x univ) (by
    funext ⟨i, hi⟩; rfl)
  intro i
  rw [factor]
  exact (ENNReal.ofReal_pos.mpr (M.pos _ _ _)).ne'

def full : (∀ i, α i) ≃ Assignment (α := α) (univ : Finset V) where
  toFun x := valuesOn x univ
  invFun a i := a ⟨i, mem_univ i⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma joint (X : Finset V) (x : ∀ i, α i) :
    ((doModel (model h M z) X (valuesOn z X)).fullJoint (valuesOn x univ)).toReal =
      M.doJoint X z x := by
  rw [doModel_fullJoint, restrict_valuesOn, ENNReal.toReal_mul, ENNReal.toReal_prod]
  have eq : valuesOn x X = valuesOn z X ↔ ∀ i ∈ X, x i = z i :=
    ⟨fun he i hi => congrFun he ⟨i, hi⟩, fun he => funext fun i => he _ i.2⟩
  simp only [eq, factor, ENNReal.toReal_ofReal (M.pos _ _ _).le, Model.doJoint]
  split <;> simp [Finset.compl_eq_univ_sdiff]

lemma margin (X S : Finset V) :
    (doProb (model h M z) X S z).toReal = marg (M.doJoint X z) S z := by
  classical
  rw [doProb, marginal, PMF.map_apply, ← (full (α := α)).tsum_eq, tsum_fintype,
    ENNReal.toReal_sum, marg, sum_filter]
  · refine sum_congr rfl fun x _ => ?_
    have eq : valuesOn z S = (full x).restrict (subset_univ S) ↔ ∀ i ∈ S, x i = z i :=
      ⟨fun he i hi => (congrFun he ⟨i, hi⟩).symm, fun he => funext fun i => (he _ i.2).symm⟩
    simp only [eq]
    split
    · exact joint h M z X x
    · exact ENNReal.toReal_zero
  · intro x _
    split
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

lemma conditional (X Y W : Finset V) :
    (eval (model h M z) (.prob Y W X) z).toReal = cond (M.doJoint X z) Y W z := by
  rw [eval_prob, ENNReal.toReal_div, margin, margin, cond]

lemma agree {X : Finset V} {x : ∀ i, α i} (hz : ∀ i ∈ X, z i = x i) :
    M.doJoint X x = M.doJoint X z := by
  funext a
  have eq : (∀ i ∈ X, a i = x i) ↔ ∀ i ∈ X, a i = z i := by
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [hz i hi]
  simp only [Model.doJoint, eq]
end
end IdTheory.Bridge
