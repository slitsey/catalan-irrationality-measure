module
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherLaw
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherFoldCharge
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedPacketNative
public import CatalanCore.Uniform.Content.Generic.UR.ArmHigherProjectedFarUniform
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL
/-- Final unconditional arithmetic law, using the guarded native uniform far producers. -/
theorem translatedArm_content_law (D : TranslatedArmDesign) (hD : D.Covers)
    :
    TranslatedArmContentLaw D := by
  apply translatedArm_content_law_of_FQ D hD
  · apply armHigherFold_native_of D hD
    · intro M hM
      exact armHigherFoldProjectedConclusion_of_far D hD M hM (armHigherFoldFarConclusion_native D hD M hM)
    · intro M hM u x hFold hAdmit _ _
      exact armHigherFold_charge D M u x hD hFold hAdmit
  · apply armHigherPivot_native_bound_of_unit_projected D hD
    · intro M hM _
      exact armHigherPivot_native_unit D hD M hM
    · intro M hM _
      exact armHigherPivotProjectedConclusion_of_far D hD M hM (armHigherPivotFarConclusion_native D hD M hM)


#print axioms translatedArm_content_law
end CatalanCore.Uniform.Content.Generic.UR
