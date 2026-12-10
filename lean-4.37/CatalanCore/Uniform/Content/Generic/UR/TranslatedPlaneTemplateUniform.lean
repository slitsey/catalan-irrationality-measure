module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedPlaneReference
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeFinal
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedPlaneReference
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateComparison
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTemplateFoldImbalance
import all CatalanCore.Uniform.Root.ClassD.ArmPlaneCoefficientScale
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL GuardedDensity MeasureTheory

private theorem slopeModeCongr {D E : TranslatedArmDesign} (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E=armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D)
    (M : TranslatedArmMode) (u : ℕ) :
    translatedClosedModeTemplate E M u=translatedClosedModeTemplate D M u := by
  have hc : armConductor E=armConductor D := by simp only [armConductor,h.shifts]
  have hv : (u : ZMod (armConductor E)).val=(u : ZMod (armConductor D)).val :=
    congrArg (fun n : ℕ => (u : ZMod n).val) hc
  have hCounted : translatedCountedTemplate E M u=translatedCountedTemplate D M u := by
    unfold translatedCountedTemplate
    rw [puClassTermsCongr h,hv]
  have hStructured : closedStructured E=closedStructured D := by
    by_cases he : armHigherStructuredSupport E
    · have hd := hSupport.mp he
      simp only [closedStructured,he,hd,decide_true]
    · have hd : ¬ armHigherStructuredSupport D := fun hd => he (hSupport.mpr hd)
      simp only [closedStructured,he,hd,decide_false]
  have hEnd (v : ℕ) : armHigherSupportEnd E M v=armHigherSupportEnd D M v :=
    puSupportEndCongr h M v
  have hImbalance : translatedImbalanceExpr E M=translatedImbalanceExpr D M := by
    simp only [translatedImbalanceExpr,translatedEntryExpr,hOrder]
  have hFold : translatedFoldExpr E M=translatedFoldExpr D M := by
    simp only [translatedFoldExpr,h.shifts]
  simp only [translatedClosedModeTemplate,closedScalar,closedPivotLeaves,
    closedUnitLeaves,closedUnitPresent,armHigherUnitOnly,armHigherUnitCutoff,closedUnitSyntax,
    closedEntryPresent,closedModeGuard,closedWindow,closedPolar,closedPivotSyntax,
    closedDebit,armHigherCountedLow,hOrder,h.shifts,hStructured,hEnd,hv,
    hCounted,hImbalance,hFold]
  congr! <;> exact Subsingleton.elim _ _

private theorem slopeCanonicalScale {D E : TranslatedArmDesign} (h : ArmLeadingScale D E) :
    ArmLeadingScale D.canonical E.canonical := by
  refine ⟨h.modes,?_,?_,?_,?_⟩
  · simpa only [finalCanonical_shifts] using h.shifts
  · simpa only [translatedCanonical_collectedTerms] using h.higherD
  · simpa only [translatedCanonical_collectedTerms] using h.higherE
  · intro M u
    simpa only [finalCanonical_class] using h.classScale M u

private theorem slopeMinFoldCont (xs : List GExpr) (E : GExpr) (x : ℝ) :
    (xs.foldl GExpr.min E).cont x =
      xs.foldl (fun a F => min a (F.cont x)) (E.cont x) := by
  induction xs generalizing E with
  | nil => rfl
  | cons F Fs ih =>
    simpa only [List.foldl_cons,GExpr.cont,GExpr.contAt] using ih (.min E F)

private theorem slopeDecodedCont {D E : TranslatedArmDesign}
    (hModes : E.modes=D.modes)
    (hMode : ∀ M, translatedClosedModeTemplate E M=translatedClosedModeTemplate D M)
    (u : ℕ) (x : ℝ) : (closedDecoded E u).cont x=(closedDecoded D u).cont x := by
  have hm (M : TranslatedArmMode) :
      (closedModeWithOffset E M u).cont x=(closedModeWithOffset D M u).cont x := by
    simp only [closedModeWithOffset,GExpr.cont,GExpr.contAt,Coeff.eval,ICoeff.eval,
      Rat.cast_zero,zero_mul,add_zero,hMode]
  cases hD : D.modes with
  | nil =>
    have hE : E.modes=[] := hModes.trans hD
    simp only [closedDecoded,hD,hE,List.map_nil]
  | cons M Ms =>
    have hE : E.modes=M::Ms := hModes.trans hD
    simp only [closedDecoded,hD,hE,List.map_cons]
    rw [slopeMinFoldCont,slopeMinFoldCont]
    simp only [List.foldl_map,
      Function.comp_def,hm]

private theorem slopeTemplateCont {D E : TranslatedArmDesign}
    (hD : D.Covers) (hE : E.Covers) (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E=armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D)
    (u : ℕ) (x : ℝ) :
    (translatedClosedTemplate E.compile u).cont x=(translatedClosedTemplate D.compile u).cont x := by
  have hO : armHigherOrder E.canonical=armHigherOrder D.canonical := by
    simpa only [finalCanonical_order] using hOrder
  have hS : armHigherStructuredSupport E.canonical ↔ armHigherStructuredSupport D.canonical := by
    simpa only [armHigherStructuredSupport,finalCanonical_order,
      translatedCanonical_collectedTerms] using hSupport
  have hm (M : TranslatedArmMode) :
      translatedClosedModeTemplate E.canonical M=translatedClosedModeTemplate D.canonical M := by
    funext v
    exact slopeModeCongr (slopeCanonicalScale h) hO hS M v
  have hd := slopeDecodedCont (D:=D.canonical) (E:=E.canonical) h.modes hm u x
  simp only [translatedClosedTemplate,translatedDesignOfPoint?_compile E hE,
    translatedDesignOfPoint?_compile D hD]
  simpa only [GExpr.cont,GExpr.contAt,closedZero,closedLine,Coeff.eval,ICoeff.eval,
    Rat.cast_zero,zero_mul,zero_add,add_zero,ite_self] using hd

private theorem slopeTemplateValue {D E : TranslatedArmDesign}
    (hD : D.Covers) (hE : E.Covers) (h : ArmLeadingScale D E)
    (hOrder : armHigherOrder E=armHigherOrder D)
    (hSupport : armHigherStructuredSupport E ↔ armHigherStructuredSupport D) :
    translatedPlaneTemplateValue translatedClosedTemplate E=
      translatedPlaneTemplateValue translatedClosedTemplate D := by
  have hc : armConductor E=armConductor D := by simp only [armConductor,h.shifts]
  unfold translatedPlaneTemplateValue
  rw [hc]
  apply congrArg (fun v : ℝ => ((armConductor D).totient : ℝ)⁻¹*v)
  apply Finset.sum_congr rfl
  intro u hu
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => slopeTemplateCont hD hE h hOrder hSupport u x)

theorem zeta3Pi2Plane_closed_template_value_uniform (T : ℚ) (hT : T ≠ 0) :
    translatedPlaneTemplateValue translatedType.template (ClassD.zeta3Pi2PlaneArm T) =
      translatedPlaneTemplateValue translatedType.template (ClassD.zeta3Pi2PlaneArm 1) := by
  change translatedPlaneTemplateValue translatedClosedTemplate _=
    translatedPlaneTemplateValue translatedClosedTemplate _
  apply slopeTemplateValue (ClassD.plane2Covers 1 one_ne_zero) (ClassD.plane2Covers T hT)
    (ClassD.plane2Scale T hT)
  · rw [puPlaneIIOrder T hT,puPlaneIIOrder 1 one_ne_zero]
  · simp only [puPlaneIISupport T hT,puPlaneIISupport 1 one_ne_zero]

theorem zeta3Pi4Plane_closed_template_value_uniform (T : ℚ) :
    translatedPlaneTemplateValue translatedType.template (ClassD.zeta3Pi4PlaneArm T) =
      translatedPlaneTemplateValue translatedType.template (ClassD.zeta3Pi4PlaneArm 1) := by
  change translatedPlaneTemplateValue translatedClosedTemplate _=
    translatedPlaneTemplateValue translatedClosedTemplate _
  apply slopeTemplateValue (ClassD.plane3Covers 1) (ClassD.plane3Covers T)
    (ClassD.plane3Scale T)
  · rw [puPlaneIIIOrder T,puPlaneIIIOrder 1]
  · simp only [puPlaneIIISupport T,puPlaneIIISupport 1]

#print axioms zeta3Pi2Plane_closed_template_value_uniform
#print axioms zeta3Pi4Plane_closed_template_value_uniform
end CatalanCore.Uniform.Content.Generic.UR
