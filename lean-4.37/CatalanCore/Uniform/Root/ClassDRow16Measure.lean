module
public import CatalanCore.Uniform.Root.ClassDRow16Kernel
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
theorem classDRow16_measure {decay rho mu : ℝ}
    (hGap : (26046263697533957/9077059067076000 : ℝ) < decay)
    (hRho : 0 < rho)
    (hMu : rho/(decay-26046263697533957/9077059067076000) < mu)
    (hDecay : HasScaledDecayD
      (classDPositiveFamily (armOrderOneCarrier zeta2TranslatedArm zeta2TranslatedCarrierData))
      (armOrderOneCarrier zeta2TranslatedArm zeta2TranslatedCarrierData).nativeScale 2 decay rho) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-mu) < |(CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p : ℝ)/q|
 := by
  have hValue : (translatedType.rootValue classDRow16Design classDRow16KernelValue).eval =
      (-26046263697533957/9077059067076000 : ℝ) := by
    rw [ConstructionType.rootValue_eval]
    have hRate (p : ℕ) : translatedType.specialRate classDRow16Design p = 0 := rfl
    simp only [hRate,Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero]
    norm_num [classDRow16KernelValue,ClosedExpr.eval,ClosedExpr.evalTerms,Rat.divInt]
  let data := zeta2TranslatedCarrierData
  refine translated_design_measure_at_named_centre classDRow16Design data.covers data.lattice
    data.degree_ge data.degree_le classDRow16_kernel hDecay (c := (2)) (by norm_num) ?_ ?_ hRho ?_
  · exact zeta2Translated_centre data
  · rw [hValue]
    linarith only [hGap]
  · simpa only [hValue,sub_eq_add_neg,neg_div] using hMu

#print axioms classDRow16_measure

end CatalanCore.Uniform.ClassD
