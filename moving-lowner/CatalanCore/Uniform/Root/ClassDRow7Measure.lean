module
public import CatalanCore.Uniform.Root.ClassDRow7Kernel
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
theorem classDRow7Third_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (trigammaSixthsArm (1/3)) (trigammaSixthsCarrierData (1/3) (Or.inl rfl))))
      (armOrderOneCarrier (trigammaSixthsArm (1/3)) (trigammaSixthsCarrierData (1/3) (Or.inl rfl))).nativeScale 2
      (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow7Design (1/3)) classDRow7ThirdKernelValue).eval =
      (-100333587264587293/29877129988151040 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow7Design (1/3)) p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow7ThirdKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := trigammaSixthsCarrierData (1/3) (Or.inl rfl)
  refine translated_design_measure_at_named_centre (classDRow7Design (1/3)) data.covers data.lattice
    data.degree_ge data.degree_le classDRow7Third_kernel hDecay (c := 2) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := trigammaSixths_centre (1/3) (Or.inl rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]
#print axioms classDRow7Third_measure


theorem classDRow7TwoThirds_measure
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (trigammaSixthsArm (2/3)) (trigammaSixthsCarrierData (2/3) (Or.inr rfl))))
      (armOrderOneCarrier (trigammaSixthsArm (2/3)) (trigammaSixthsCarrierData (2/3) (Or.inr rfl))).nativeScale 2
      (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow7Design (2/3)) classDRow7TwoThirdsKernelValue).eval =
      (-100333587264587293/29877129988151040 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow7Design (2/3)) p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow7TwoThirdsKernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := trigammaSixthsCarrierData (2/3) (Or.inr rfl)
  refine translated_design_measure_at_named_centre (classDRow7Design (2/3)) data.covers data.lattice
    data.degree_ge data.degree_le classDRow7TwoThirds_kernel hDecay (c := 2) (by norm_num) ?_ ?_ ?_ ?_
  · have hCentre := trigammaSixths_centre (2/3) (Or.inr rfl) data
    norm_num at hCentre ⊢
    exact hCentre
  all_goals norm_num [hValue]
#print axioms classDRow7TwoThirds_measure

end CatalanCore.Uniform.ClassD
