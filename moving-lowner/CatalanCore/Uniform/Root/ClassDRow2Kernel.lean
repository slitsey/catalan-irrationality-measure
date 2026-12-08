module
public import CatalanCore.Uniform.Root.ClassDRow2
public import CatalanCore.Uniform.Content.Machine.SparseIntegrate
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmSortedValueParts
public import CatalanMeasure.CellCert.RawInts
import all CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeTemplate
import all CatalanCore.Uniform.Content.Generic.UR.ArmFormulaGExpr
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineGExpr

@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Content.Generic.HOL Content.Generic.UR Content.Generic.UR.GuardedDensity

/-- The standalone interpreter's first-sign result; checked below by the kernel. -/
def classDRow2ThirdKernelValue : ClosedExpr :=
  ⟨Rat.divInt ((raw_ints% [-99832007843881]).headD 0)
      ((raw_ints% [32339127744000]).headD 0), [], [], [], []⟩

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow2Third_kernel :
    classIntegrateC (translatedType.conductor classDRow2ThirdDesign)
      (translatedType.template classDRow2ThirdDesign.compile)
      (translatedType.window classDRow2ThirdDesign)=some classDRow2ThirdKernelValue := by
  rw [← classIntegrateSparseC_eq]
  change classIntegrateSparseC (armConductor classDRow2ThirdDesign)
    (translatedClosedTemplate classDRow2ThirdDesign.compile)
    (translatedWindow classDRow2ThirdDesign)=some classDRow2ThirdKernelValue
  let M : TranslatedArmMode := ⟨(6032/59160)/(1+6032/59160),[(1,(15045/59160)/(1+6032/59160))]⟩
  have hshape (u : ℕ) : translatedClosedTemplate classDRow2ThirdDesign.compile u =
      .add (.add (translatedCountedTemplate classDRow2ThirdDesign.canonical M u)
        (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
          ⟨-(armHigherDebit classDRow2ThirdDesign.canonical M:ℚ),.constant 1⟩))
        (.choose (translatedPeriodGuard (translatedClosedStart classDRow2ThirdDesign.canonical))
          (closedLine 0 0) (closedLine 0 0)) := by
    rw [translatedClosedTemplate,translatedDesignOfPoint?_compile _ classDRow2Third_covers]
    change (closedModeWithOffset classDRow2ThirdDesign.canonical M u).add
      (.choose (translatedPeriodGuard (translatedClosedStart classDRow2ThirdDesign.canonical))
        closedZero closedZero) = _
    have hs : closedStructured classDRow2ThirdDesign.canonical=false := by decide +kernel
    have he : closedEntryPresent classDRow2ThirdDesign.canonical M=false := by decide +kernel
    simp only [closedModeWithOffset,translatedClosedModeTemplate,closedPivotLeaves,
      closedUnitLeaves,closedUnitPresent,closedScalar,hs,he,Bool.false_and,Bool.false_eq_true,ite_false,List.append_nil,
      List.foldl_nil,closedZero]
  rw [funext hshape]
  have hsimple : classDRow2ThirdDesign.canonical.collectedTerms.all (fun t => t.2.1 == 1)=true := by
    decide +kernel
  simp only [translatedCountedTemplate,armModeClassTerms,hsimple,ite_true]
  simp_rw [← LownerArmClass.sortedSimpleTerms_eq]
  decide +kernel

#print axioms classDRow2Third_kernel
/-- The second standalone expected value agrees with the first class average. -/
def classDRow2TwoThirdsKernelValue : ClosedExpr := classDRow2ThirdKernelValue

set_option profiler true in
set_option profiler.threshold 1 in
theorem classDRow2TwoThirds_kernel :
    classIntegrateC (translatedType.conductor classDRow2TwoThirdsDesign)
      (translatedType.template classDRow2TwoThirdsDesign.compile)
      (translatedType.window classDRow2TwoThirdsDesign)=some classDRow2TwoThirdsKernelValue := by
  rw [← classIntegrateSparseC_eq]
  change classIntegrateSparseC (armConductor classDRow2TwoThirdsDesign)
    (translatedClosedTemplate classDRow2TwoThirdsDesign.compile)
    (translatedWindow classDRow2TwoThirdsDesign)=some classDRow2TwoThirdsKernelValue
  let M : TranslatedArmMode := ⟨(6032/59160)/(1+6032/59160),[(1,(15045/59160)/(1+6032/59160))]⟩
  have hshape (u : ℕ) : translatedClosedTemplate classDRow2TwoThirdsDesign.compile u =
      .add (.add (translatedCountedTemplate classDRow2TwoThirdsDesign.canonical M u)
        (.affine ⟨0,.constant 1⟩ ⟨0,.constant 1⟩
          ⟨-(armHigherDebit classDRow2TwoThirdsDesign.canonical M:ℚ),.constant 1⟩))
        (.choose (translatedPeriodGuard (translatedClosedStart classDRow2TwoThirdsDesign.canonical))
          (closedLine 0 0) (closedLine 0 0)) := by
    rw [translatedClosedTemplate,translatedDesignOfPoint?_compile _ classDRow2TwoThirds_covers]
    change (closedModeWithOffset classDRow2TwoThirdsDesign.canonical M u).add
      (.choose (translatedPeriodGuard (translatedClosedStart classDRow2TwoThirdsDesign.canonical))
        closedZero closedZero) = _
    have hs : closedStructured classDRow2TwoThirdsDesign.canonical=false := by decide +kernel
    have he : closedEntryPresent classDRow2TwoThirdsDesign.canonical M=false := by decide +kernel
    simp only [closedModeWithOffset,translatedClosedModeTemplate,closedPivotLeaves,
      closedUnitLeaves,closedUnitPresent,closedScalar,hs,he,Bool.false_and,Bool.false_eq_true,ite_false,List.append_nil,
      List.foldl_nil,closedZero]
  rw [funext hshape]
  have hsimple : classDRow2TwoThirdsDesign.canonical.collectedTerms.all (fun t => t.2.1 == 1)=true := by
    decide +kernel
  simp only [translatedCountedTemplate,armModeClassTerms,hsimple,ite_true]
  simp_rw [← LownerArmClass.sortedSimpleTerms_eq]
  decide +kernel


theorem classDRow2Third_m01 (N0 : ℕ) (center : ℝ)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow2ThirdDesign) N0 center
        (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0))
      (armScale classDRow2ThirdDesign) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow2ThirdDesign) N0 center
        (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0))
      (armScale classDRow2ThirdDesign) mu a b) :
    TranslatedM01Conclusion classDRow2ThirdDesign (translatedType.window classDRow2ThirdDesign) N0 center
      (translatedDesignM01Polynomial classDRow2ThirdDesign classDRow2Third_covers N0)
      (translatedType.rootValue classDRow2ThirdDesign classDRow2ThirdKernelValue).eval Decay rho mu a b := by
  exact classDRow2Third_kernel_to_m01 N0 center classDRow2ThirdKernelValue classDRow2Third_kernel hDecay hNV

theorem classDRow2TwoThirds_m01 (N0 : ℕ) (center : ℝ)
    {Decay rho mu a b : ℝ}
    (hDecay : HasScaledDecayD
      (contentTailFamily (armScale classDRow2TwoThirdsDesign) N0 center
        (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0))
      (armScale classDRow2TwoThirdsDesign) 2 Decay rho)
    (hNV : NVWindow
      (contentTailFamily (armScale classDRow2TwoThirdsDesign) N0 center
        (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0))
      (armScale classDRow2TwoThirdsDesign) mu a b) :
    TranslatedM01Conclusion classDRow2TwoThirdsDesign (translatedType.window classDRow2TwoThirdsDesign) N0 center
      (translatedDesignM01Polynomial classDRow2TwoThirdsDesign classDRow2TwoThirds_covers N0)
      (translatedType.rootValue classDRow2TwoThirdsDesign classDRow2TwoThirdsKernelValue).eval Decay rho mu a b := by
  exact classDRow2TwoThirds_kernel_to_m01 N0 center classDRow2TwoThirdsKernelValue classDRow2TwoThirds_kernel hDecay hNV

#print axioms classDRow2TwoThirds_kernel
#print axioms classDRow2Third_m01
#print axioms classDRow2TwoThirds_m01
end CatalanCore.Uniform.ClassD
