module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedUnitAssignmentCount
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Finset

private theorem unitEmptyPivot_labels (M : TranslatedArmMode) (n p : ℕ)
    (Q : ArmHigherPivotShape) (side : Bool) (hP : Q.principalPeriods=0)
    (hA : Q.alternatingPeriods=0) : armHigherBorderedPivotLabels M n p Q side=[] := by
  simp [armHigherBorderedPivotLabels,armHigherNativePivot,TranslatedLownerPivot.labels,hP,hA]

/-- Zero-size pivot notation is used only to reuse the existing physical
classifier/count theorem. Its label list is exactly the uneliminated list. -/
private theorem unitPhysical_labels (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape) (side : Bool)
    (hP : Q.principalPeriods=0) (hA : Q.alternatingPeriods=0) :
    armHigherBorderedLabels D M n deleted p Q side=
      (armHigherNativePhysicalLabels D M n deleted side).map (fun w => (w,false)) := by
  rw [armHigherBorderedLabels,unitEmptyPivot_labels M n p Q side hP hA,
    unitEmptyPivot_labels M n p Q (!side) hP hA]
  simp [translatedLownerResidual]

private theorem unitList_sum_getD {α : Type} (xs : List α) (default : α) (f : α→ℝ) :
    (∑ i : Fin xs.length,f (xs.getD i.val default))=(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,List.getD_cons_zero,Fin.val_succ,List.getD_cons_succ,
      ih,List.map_cons,List.sum_cons]

/-- The counted physical list and native frame use exactly the same
finite sum, not merely equal cardinalities or an external normalization. -/
private theorem unitPhysical_sum (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (n p : ℕ) (deleted : List ℕ) (Q : ArmHigherPivotShape) (side : Bool)
    (hP : Q.principalPeriods=0) (hA : Q.alternatingPeriods=0) (f : ℕ × Bool→ℝ) :
    let xs := armHigherBorderedLabels D M n deleted p Q side
    let F := armNativeFrame D M n deleted (0:ℚ)
    (∑ i : Fin xs.length,f (xs.getD i.val (0,false)))=
      ∑ i : Fin F.n,f ((if side then F.xs i else F.ys i).toNat+armModeMoveAt M n 1,false) := by
  dsimp only
  rw [unitList_sum_getD,unitPhysical_labels D M n p deleted Q side hP hA,List.map_map]
  unfold armHigherNativePhysicalLabels
  rw [List.map_map,←Fin.sum_univ_def]
  rfl

#print axioms unitPhysical_labels
#print axioms unitPhysical_sum
end CatalanCore.Uniform.Content.Generic.UR
