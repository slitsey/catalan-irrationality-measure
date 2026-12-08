module
public import CatalanCore.Uniform.Root.ClassDRow8Kernel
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

theorem classDRow8_measure (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier (trigammaFifthsSubZeta2Arm a) (trigammaFifthsSubZeta2CarrierData a ha hb)))
      (armOrderOneCarrier (trigammaFifthsSubZeta2Arm a) (trigammaFifthsSubZeta2CarrierData a ha hb)).nativeScale 2
      (3.82728) (7.1454)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.607 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/5) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| := by
  have hValue : (translatedType.rootValue (classDRow8Design a) classDRow8A1KernelValue).eval =
      (-(207040586360248453/61446824210661120) : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate (classDRow8Design a) p=0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow8A1KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  have he : classIntegrateC (translatedType.conductor (classDRow8Design a))
      (translatedType.template (classDRow8Design a).compile)
      (translatedType.window (classDRow8Design a))=some classDRow8A1KernelValue := by
    interval_cases a
    · exact classDRow8A1_kernel
    · exact classDRow8A2_kernel
    · exact classDRow8A3_kernel
    · exact classDRow8A4_kernel
  let data := trigammaFifthsSubZeta2CarrierData a ha hb
  refine translated_design_measure_at_named_centre (classDRow8Design a) data.covers data.lattice
    data.degree_ge data.degree_le he hDecay (c := 1) (by norm_num) ?_ ?_ ?_ ?_
  · exact trigammaFifthsSubZeta2_centre a ha hb data
  · rw [hValue]
    norm_num
  · norm_num
  · rw [hValue]
    norm_num

#print axioms classDRow8_measure
end CatalanCore.Uniform.ClassD
