module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureNative

@[expose] public section

set_option autoImplicit false
set_option Elab.async false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset CatalanCore.Uniform
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Support

/-- Apply the signed arm formula, the pinned analytic decay and the N02 window
    to the same positive Class D carrier and the same physical rank. -/
theorem classD_measure (D : TranslatedArmDesign) (F : ClassDDesign)
    (A : ClassDArmBinding D F) (hD : D.Covers) (hBulk : ArmBulkBound D)
    (hStep : F.LownerStep) {e : ClosedExpr} (he : armLambdaFormula D = some e)
    {v decay ρ μ : ℝ} (hv : v ≤ e.eval)
    (hDecay : HasScaledDecayD (classDPositiveFamily F) F.nativeScale 2 decay ρ)
    (hGap : 0 < decay + v) (hρ : 0 < ρ) (hμ : ρ / (decay + v) < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ) ^ (-μ) < |F.centre - (p : ℝ) / q| :=
  classD_measure_of_content D F A hD hStep (arm_content D hD hBulk he)
    hv hDecay hGap hρ hμ

theorem classD_arm_covers_of_formula {D : TranslatedArmDesign} {e : ClosedExpr}
    (he : armLambdaFormula D = some e) : D.Covers := by
  by_contra h
  simp only [armLambdaFormula, ite_eq_right h, reduceCtorEq] at he

#print axioms classD_measure

end CatalanCore.Uniform.Content.Generic.UR
