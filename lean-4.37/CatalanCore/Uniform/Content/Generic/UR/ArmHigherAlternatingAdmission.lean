module

public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCore

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR

open HOL

/-- Consecutive prefix with a paired alternating tail, degree zero.
Reuses the committed FoldCore nondegeneracy proof (Paper II Theorem 9.4;
MOVING-JET-PERIOD-CLEARING, Complete-period pivots). The shape kind is a tag:
the local period lists and entries depend only on its counts and degree. -/
theorem armHigherAlternatingPivot_admitted
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (κ m : ℕ) (hSupport : armHigherStructuredSupport D)
    (hH : armHigherOrder D = 2) (hx : 0 < x) :
    armHigherPivotAdmitted D M u x ⟨.alternating, κ, 2 * m, 0⟩ := by
  apply armHigherFoldPivot_admitted D M u x κ m hSupport hH hx
  intro I hI
  obtain ⟨hlo, hwidth, hhi⟩ := armHigherResidueCells_bounds D M u hx hI
  constructor <;> unfold armHigherCellMid <;> linarith

/-- Admission of exactly the alternating configuration emitted by armHigherPivots. -/
theorem armHigherAlternating_admitted
    (D : TranslatedArmDesign) (M : TranslatedArmMode) (u : ℕ) (x : ℚ)
    (hSupport : armHigherStructuredSupport D) (hH : armHigherOrder D = 2)
    (hx : 0 < x) :
    let s := armModeRankSuffix M
    let g := armModeRankMove M 1
    let principal := ⌊(g + 1) / x⌋₊ + 1
    let stop := ⌊(g + 1 + 2 * s) / x⌋₊ + 1
    armHigherPivotAdmitted D M u x
      ⟨.alternating, principal, 2 * ((stop - principal + 1) / 2), 0⟩ := by
  exact armHigherAlternatingPivot_admitted D M u x _ _ hSupport hH hx

#print axioms armHigherAlternatingPivot_admitted
#print axioms armHigherAlternating_admitted

end CatalanCore.Uniform.Content.Generic.UR
