module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmMeasureGeneric

@[expose] public section

set_option autoImplicit false
set_option Elab.async false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

open Filter Finset Polynomial GaussField
open CatalanCore.Uniform CatalanCore.Uniform.Content.Generic.HOL

/-- The signed arm liminf is uniform in all declared modes and legal deleted lists. -/
theorem arm_member_score_eventually (D : TranslatedArmDesign) (hD : D.Covers)
    (hBulk : ArmBulkBound D) {e : ClosedExpr} (he : armLambdaFormula D = some e)
    {v ε : ℝ} (hv : v ≤ e.eval) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ M ∈ D.modes, ∀ deleted : List ℕ,
      deleted.length ≤ D.depth → (∀ j ∈ deleted, j < armScale D k) →
      ((v - ε : ℝ) : EReal) < armMemberScore D M (armScale D k) deleted :=
  arm_member_score_eventually_of_content D hD (arm_content D hD hBulk he) hv hε

theorem arm_member_multiplier_eventually (D : TranslatedArmDesign) (hD : D.Covers)
    (hBulk : ArmBulkBound D) {e : ClosedExpr} (he : armLambdaFormula D = some e)
    {v ε : ℝ} (hv : v ≤ e.eval) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ M ∈ D.modes, ∀ deleted : List ℕ,
      deleted.length ≤ D.depth → (∀ j ∈ deleted, j < armScale D k) →
      Real.log (armMemberMultiplier D M (armScale D k) deleted v : ℝ) ≤
        (-v + ε) * (armScale D k : ℝ) ^ 2 :=
  arm_member_multiplier_eventually_of_content D hD (arm_content D hD hBulk he) hv hε

#print axioms arm_member_score_eventually
#print axioms arm_member_multiplier_eventually

end CatalanCore.Uniform.Content.Generic.UR
