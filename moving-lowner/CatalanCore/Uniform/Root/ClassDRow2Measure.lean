module
public import CatalanCore.Uniform.Root.ClassDRow2Kernel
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
open CatalanCore.Uniform.Decay.Class
theorem classDRow2Third_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (chiThreeShiftPi2Over9Arm (1/3))
        (chiThreeShiftPi2Over9CarrierData (1/3) (Or.inl rfl))))
      (armOrderOneCarrier (chiThreeShiftPi2Over9Arm (1/3))
        (chiThreeShiftPi2Over9CarrierData (1/3) (Or.inl rfl))).nativeScale 2
      (40135/10000) (80129/10000)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 + Real.pi^2/9) - (p : ℝ)/q|

 := by
  have hValue : (translatedType.rootValue classDRow2ThirdDesign classDRow2ThirdKernelValue).eval =
      (-99832007843881/32339127744000 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate classDRow2ThirdDesign p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow2ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := chiThreeShiftPi2Over9CarrierData (1/3) (Or.inl rfl)
  refine translated_design_measure_at_named_centre classDRow2ThirdDesign data.covers data.lattice
    data.degree_ge data.degree_le classDRow2Third_kernel hDecay (c := (9/2)) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := chiThreeShiftPi2Over9_centre (1/3) (Or.inl rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]

#print axioms classDRow2Third_measure

theorem classDRow2TwoThirds_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (chiThreeShiftPi2Over9Arm (2/3))
        (chiThreeShiftPi2Over9CarrierData (2/3) (Or.inr rfl))))
      (armOrderOneCarrier (chiThreeShiftPi2Over9Arm (2/3))
        (chiThreeShiftPi2Over9CarrierData (2/3) (Or.inr rfl))).nativeScale 2
      (40135/10000) (80129/10000)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-(8.649 : ℝ)) < |(CatalanFrames.P6.chi3L2 - Real.pi^2/9) - (p : ℝ)/q|

 := by
  have hValue : (translatedType.rootValue classDRow2TwoThirdsDesign classDRow2TwoThirdsKernelValue).eval =
      (-99832007843881/32339127744000 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate classDRow2TwoThirdsDesign p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow2TwoThirdsKernelValue,classDRow2ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := chiThreeShiftPi2Over9CarrierData (2/3) (Or.inr rfl)
  refine translated_design_measure_at_named_centre classDRow2TwoThirdsDesign data.covers data.lattice
    data.degree_ge data.degree_le classDRow2TwoThirds_kernel hDecay (c := (-9/2)) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := chiThreeShiftPi2Over9_centre (2/3) (Or.inr rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]

#print axioms classDRow2TwoThirds_measure

end CatalanCore.Uniform.ClassD

