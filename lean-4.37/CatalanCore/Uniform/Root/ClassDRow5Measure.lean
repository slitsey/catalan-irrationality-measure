module
public import CatalanCore.Uniform.Root.ClassDRow5Kernel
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

theorem classDRow5_measure (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (chiThreeShiftTwoPi2Over27Arm s) (chiThreeShiftTwoPi2Over27CarrierData s hs)))
      (armOrderOneCarrier (chiThreeShiftTwoPi2Over27Arm s) (chiThreeShiftTwoPi2Over27CarrierData s hs)).nativeScale 2
      (3.65695) (6.695)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow5Design s) classDRow5ThirdKernelValue).eval =
      (-(2826865389239469439/911539293743453760) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow5Design s) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow5ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow5Design s))
      (translatedType.template (classDRow5Design s).compile)
      (translatedType.window (classDRow5Design s))=some classDRow5ThirdKernelValue := by
    rcases hs with rfl | rfl
    · exact classDRow5Third_kernel
    · exact classDRow5TwoThirds_kernel
  let data := chiThreeShiftTwoPi2Over27CarrierData s hs
  refine translated_design_measure_at_named_centre (classDRow5Design s) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := (if s = 1/3 then 9 else -9)) (by split <;> norm_num) ?_ ?_ ?_ ?_
  · exact chiThreeShiftTwoPi2Over27_centre s hs data
  all_goals norm_num [hValue]

#print axioms classDRow5_measure
end CatalanCore.Uniform.ClassD
