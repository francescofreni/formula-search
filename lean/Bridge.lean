import BridgeGraph
import BridgeModel

open PearlDoCalculus DoCalc Finset
namespace IdTheory.Bridge

/-- PearlDoCalculus discharges the premise used by all IdTheory sufficiency
theorems. The reference assignment z supplies values outside each parent
set; locality makes that choice immaterial, even for empty value types. -/
theorem doCalculusAll : DoCalculusAll := by
  intro n card
  constructor
  · intro G h M X Y Z W x z hz _xy _xz _xw _yz _yw _zw sep
    have e : Same G (dag h) := fun _ _ => Iff.rfl
    have dy : Disjoint Y (X ∪ W) := disjoint_union_right.mpr ⟨_xy.symm, _yw⟩
    have dz : Disjoint Z (X ∪ W) := disjoint_union_right.mpr ⟨_xz.symm, _zw⟩
    have r := eval_rule1 _ _ (positive h M z) X Y W Z dy dz (by simp)
      ((e.cut X).sep dy dz sep) z
    rw [agree M z hz, union_comm Z W, ← conditional h, ← conditional h, r]
  · intro G h M X Y Z W x z hz _xy _xz _xw yz _yw _zw sep
    have e : Same G (dag h) := fun _ _ => Iff.rfl
    have dy : Disjoint Y (X ∪ W) := disjoint_union_right.mpr ⟨_xy.symm, _yw⟩
    have dz : Disjoint Z (X ∪ W) := disjoint_union_right.mpr ⟨_xz.symm, _zw⟩
    have r := eval_rule2 _ _ (positive h M z) X Y Z W yz dz.symm dy (by simp)
      (((e.cut X).out Z).sep dy dz sep) z
    rw [agree M z hz, ← conditional h, ← conditional h, r]
  · intro G h M X Y Z W x z hz _xy _xz _xw yz _yw _zw sep
    have e : Same G (dag h) := fun _ _ => Iff.rfl
    have dy : Disjoint Y (X ∪ W) := disjoint_union_right.mpr ⟨_xy.symm, _yw⟩
    have dz : Disjoint Z (X ∪ W) := disjoint_union_right.mpr ⟨_xz.symm, _zw⟩
    rw [(e.cut X).z2] at sep
    have r := eval_rule3 _ _ (positive h M z) X Y Z W yz dz.symm dy (by simp)
      (((e.cut X).cut _).sep dy dz sep) z
    rw [agree M z hz, ← conditional h, ← conditional h, r]

#print axioms doCalculusAll
end IdTheory.Bridge
