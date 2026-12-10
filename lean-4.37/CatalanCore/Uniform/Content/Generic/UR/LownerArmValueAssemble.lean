module

public import CatalanCore.Uniform.Content.Generic.UR.LownerChi3PureFormulaValue

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL

/-- Assemble independent unit values in a single mode, for either order branch. -/
theorem armLambdaFormula_of_single_mode_value (D : TranslatedArmDesign) (M : TranslatedArmMode)
    (units : List ℕ) (pieces : ℕ → List GuardedAffineInterval) (v : ℚ)
    (hCovers : D.Covers) (hMode : D.modes = [M])
    (hTerms : translatedArmModeTerms D M = lownerArmUnitAverage units pieces)
    (hValue : (units.map fun u => guardedAffineValue .direct (pieces u)).sum /
      (units.length : ℚ) = v) :
    armLambdaFormula D = some ⟨v, [], [], [], []⟩ := by
  have hSelected : armLambdaTerms D = translatedArmModeTerms D M := by
    rw [armLambdaTerms, hMode]
    rfl
  simp only [armLambdaFormula, if_pos hCovers, hSelected, hTerms,
    lownerArmUnitAverage_value, hValue]

#print axioms armLambdaFormula_of_single_mode_value

end CatalanCore.Uniform.Content.Generic.UR
