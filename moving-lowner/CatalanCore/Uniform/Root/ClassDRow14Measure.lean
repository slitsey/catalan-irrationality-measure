module
public import CatalanCore.Uniform.Root.ClassDRow14Kernel
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedTypeNamedMeasure
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecordCentres
public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDRecords
@[expose] public section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace CatalanCore.Uniform.ClassD
open Filter Finset Content.Generic.HOL Content.Generic.UR
open CatalanCore CatalanFrames.P6
open CatalanCore.Uniform.Decay.Class

theorem classDRow14_measure (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (kstarTranslatedArm s) (catalanTwentyFourShiftThirteenPi2Over6CarrierData s hs)))
      (armOrderOneCarrier (kstarTranslatedArm s) (catalanTwentyFourShiftThirteenPi2Over6CarrierData s hs)).nativeScale 2
      (3.5943943327) (7.3762276)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow14Design s) classDRow14QuarterKernelValue).eval =
      (-(346959116550734401697/97333773153617080080) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow14Design s) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow14QuarterKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow14Design s))
      (translatedType.template (classDRow14Design s).compile)
      (translatedType.window (classDRow14Design s))=some classDRow14QuarterKernelValue := by
    rcases hs with rfl | rfl
    · exact classDRow14Quarter_kernel
    · exact classDRow14ThreeQuarters_kernel
  let data := catalanTwentyFourShiftThirteenPi2Over6CarrierData s hs
  refine translated_design_measure_at_named_centre (classDRow14Design s) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := (if s = 1/4 then 1 else -1)) (by split <;> norm_num) ?_ ?_ ?_ ?_
  · exact catalanTwentyFourShiftThirteenPi2Over6_centre s hs data
  all_goals norm_num [hValue]

#print axioms classDRow14_measure
end CatalanCore.Uniform.ClassD
