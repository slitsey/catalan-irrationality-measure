module

public import CatalanCore.Uniform.Content.Generic.UR.BetaTemplateTail
public import CatalanCore.Uniform.Content.Machine.ContentLaw
public import CatalanCore.Uniform.Content.Machine.TailEmit

/-! # The Beta-Cauchy construction type

`betaType : ConstructionType GExpr.tailEmit betaLawG`, assembled from the built fields:
the package (`BetaPackage`, `BetaSpecialPrimes`), BT-disc and BT-le (`BetaTemplate`), BT-wf
(`BetaTemplateWF`) and the padded template with BT-tail (`BetaTemplateTail`: the template field is
`betaTemplatePad`, the template padded by an always-true integer guard so that the emitter's period
starts beyond the gain-window threshold).
-/

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open CatalanCore.Uniform.Content.Generic.HOL CatalanMeasure.Parametric

noncomputable section

/-- The Beta-Cauchy construction type at the row guard. -/
def betaType : ConstructionType GExpr.tailEmit betaLawG where
  conductor := betaConductor
  conductor_pos := betaConductor_pos
  window := betaWindow
  window_pos := betaWindow_pos
  special := betaSpecial
  specialList := betaSpecialList
  specialList_nodup := betaSpecialList_nodup
  specialList_toFinset := betaSpecialList_toFinset
  special_prime := betaSpecial_prime
  conductor_special := betaConductor_special
  template := betaTemplatePad
  template_wf := fun S hS u _ _ => betaTemplatePad_wf S hS u
  bad := betaBad
  bad_mass := fun S hS => betaBad_mass S hS
  bulkL := betaBulkL
  bulkL_pos := betaBulkL_pos
  bulk_cover := fun S hS => betaBulk_cover S hS
  template_le_valuation := fun S hS k p hp hb _ _ =>
    betaTemplatePad_le_valuation_scale S hS k p hp hb _
  tail_ok := fun S hS u _ _ => betaTemplatePad_tail_ok S hS u
  exterior := fun S hS => betaExterior S hS
  exceptional := fun S hS => betaExceptional S hS
  specialScore := betaSpecialScore
  specialRate := betaSpecialRate
  specialRate_tendsto := fun S hS p hp => betaSpecialRate_tendsto_G S hS p hp
  special_below := fun S hS k p hp hle => betaSpecial_below_G S hS k p hp hle

end

end CatalanCore.Uniform.Content.Generic.UR

#print axioms CatalanCore.Uniform.Content.Generic.UR.betaType
