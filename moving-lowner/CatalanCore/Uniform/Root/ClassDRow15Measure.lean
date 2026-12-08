module
public import CatalanCore.Uniform.Root.ClassDRow15Kernel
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
theorem classDRow15Quarter_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (catalanShiftFivePi2Over48Arm (1/4)) (catalanShiftFivePi2Over48CarrierData (1/4) (Or.inl rfl))))
      (armOrderOneCarrier (catalanShiftFivePi2Over48Arm (1/4)) (catalanShiftFivePi2Over48CarrierData (1/4) (Or.inl rfl))).nativeScale 2
      (78113/20000) (784579/100000)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-(18.856 : ℝ)) <
      |(CatalanLambda.Decay.catalanG + 5 * Real.pi^2/48) - (p : ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow15Design (1/4)) classDRow15QuarterKernelValue).eval =
      (-126168178273507/36156103708725 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow15Design (1/4)) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow15QuarterKernelValue,classDRow15QuarterKernelValue,
      ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := catalanShiftFivePi2Over48CarrierData (1/4) (Or.inl rfl)
  refine translated_design_measure_at_named_centre (classDRow15Design (1/4))
    data.covers data.lattice data.degree_ge data.degree_le classDRow15Quarter_kernel hDecay
    (c := (8)) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := catalanShiftFivePi2Over48_centre (1/4) (Or.inl rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]

#print axioms classDRow15Quarter_measure


theorem classDRow15ThreeQuarters_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (catalanShiftFivePi2Over48Arm (3/4)) (catalanShiftFivePi2Over48CarrierData (3/4) (Or.inr rfl))))
      (armOrderOneCarrier (catalanShiftFivePi2Over48Arm (3/4)) (catalanShiftFivePi2Over48CarrierData (3/4) (Or.inr rfl))).nativeScale 2
      (78113/20000) (784579/100000)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-(18.856 : ℝ)) <
      |(CatalanLambda.Decay.catalanG - 5 * Real.pi^2/48) - (p : ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow15Design (3/4)) classDRow15ThreeQuartersKernelValue).eval =
      (-126168178273507/36156103708725 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow15Design (3/4)) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow15ThreeQuartersKernelValue,classDRow15QuarterKernelValue,
      ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := catalanShiftFivePi2Over48CarrierData (3/4) (Or.inr rfl)
  refine translated_design_measure_at_named_centre (classDRow15Design (3/4))
    data.covers data.lattice data.degree_ge data.degree_le classDRow15ThreeQuarters_kernel hDecay
    (c := (-8)) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := catalanShiftFivePi2Over48_centre (3/4) (Or.inr rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]

#print axioms classDRow15ThreeQuarters_measure

end CatalanCore.Uniform.ClassD

