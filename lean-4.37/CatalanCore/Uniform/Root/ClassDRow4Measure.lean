module
public import CatalanCore.Uniform.Root.ClassDRow4Kernel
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

theorem classDRow4_measure (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (chiThreeShiftPi2Over27Arm s) (chiThreeShiftPi2Over27CarrierData s hs)))
      (armOrderOneCarrier (chiThreeShiftPi2Over27Arm s) (chiThreeShiftPi2Over27CarrierData s hs)).nativeScale 2
      (3.6598) (6.73196)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.831 : ℝ)) < |(if s = 1/3 then chi3L2 - Real.pi ^ 2 / 27 else chi3L2 + Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow4Design s) classDRow4ThirdKernelValue).eval =
      (-(317531338191420461/101282143749272640) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow4Design s) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow4ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow4Design s))
      (translatedType.template (classDRow4Design s).compile)
      (translatedType.window (classDRow4Design s))=some classDRow4ThirdKernelValue := by
    rcases hs with rfl | rfl
    · exact classDRow4Third_kernel
    · exact classDRow4TwoThirds_kernel
  let data := chiThreeShiftPi2Over27CarrierData s hs
  refine translated_design_measure_at_named_centre (classDRow4Design s) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := (if s = 1/3 then 9/2 else -9/2)) (by split <;> norm_num) ?_ ?_ ?_ ?_
  · exact chiThreeShiftPi2Over27_centre s hs data
  all_goals norm_num [hValue]

#print axioms classDRow4_measure
end CatalanCore.Uniform.ClassD
