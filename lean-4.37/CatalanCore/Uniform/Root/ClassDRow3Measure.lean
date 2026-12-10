module
public import CatalanCore.Uniform.Root.ClassDRow3Kernel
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

theorem classDRow3_measure (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (chiThreeShiftPi2Over18Arm s) (chiThreeShiftPi2Over18CarrierData s hs)))
      (armOrderOneCarrier (chiThreeShiftPi2Over18Arm s) (chiThreeShiftPi2Over18CarrierData s hs)).nativeScale 2
      (3.71321) (6.87735)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.507 : ℝ)) < |(if s = 1/3 then chi3L2 + Real.pi ^ 2 / 18 else chi3L2 - Real.pi ^ 2 / 18) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow3Design s) classDRow3ThirdKernelValue).eval =
      (-(206139532017591/63045218642560) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow3Design s) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow3ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow3Design s))
      (translatedType.template (classDRow3Design s).compile)
      (translatedType.window (classDRow3Design s))=some classDRow3ThirdKernelValue := by
    rcases hs with rfl | rfl
    · exact classDRow3Third_kernel
    · exact classDRow3TwoThirds_kernel
  let data := chiThreeShiftPi2Over18CarrierData s hs
  refine translated_design_measure_at_named_centre (classDRow3Design s) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := (if s = 1/3 then 18 else -18)) (by split <;> norm_num) ?_ ?_ ?_ ?_
  · exact chiThreeShiftPi2Over18_centre s hs data
  all_goals norm_num [hValue]

#print axioms classDRow3_measure
end CatalanCore.Uniform.ClassD
