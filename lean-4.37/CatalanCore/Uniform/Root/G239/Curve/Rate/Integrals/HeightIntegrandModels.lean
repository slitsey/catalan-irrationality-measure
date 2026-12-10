module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedModels
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def heightLeftFunction (η : Fin 8 → ℝ) (z : ℂ) : ℂ :=
  (heightParameterFunctions.yw η z+(z+z⁻¹)/4*heightCorrectedFunction true heightZeroInput η z-
    heightCorrectedFunction false heightTwoInput η z)*heightDerivativeFunction η z

noncomputable def heightRightFunction (η : Fin 8 → ℝ) (z : ℂ) : ℂ :=
  (heightParameterFunctions.yw η z+(z+z⁻¹)/4*heightCorrectedFunction true heightThreeInput η z-
    heightCorrectedFunction false heightTwoInput η z)*heightDerivativeFunction η z

theorem height_integrand_models :
    Nonempty (heightLeftJet.Realizes 8 unitBases 2048 unitScale heightLeftFunction) ∧
    Nonempty (heightRightJet.Realizes 8 unitBases 2048 unitScale heightRightFunction) := by
  have H := sharpOperations_relates 8 unitBases 2048 unitScale 32
    (by decide) (by decide) (by decide) unitScale_pos rfl unitScale_pos
  have hf0 := quadraticRootPrepare_facts height_joint_facts.1
  have hf2 := quadraticRootPrepare_facts height_joint_facts.2.1
  have hf3 := quadraticRootPrepare_facts height_joint_facts.2.2.1
  have h0 : Nonempty (heightZeroResult.corrected.Realizes 8 unitBases 2048 unitScale
      (heightCorrectedFunction true heightZeroInput)) := by
    simpa only [heightZeroResult,heightRootJetCoefficients,ite_true] using
      height_root_corrected_model true heightZeroInput hf0.1 hf0.2.1
  have h2 : Nonempty (heightTwoResult.corrected.Realizes 8 unitBases 2048 unitScale
      (heightCorrectedFunction false heightTwoInput)) := by
    simpa only [heightTwoResult,heightRootJetCoefficients,Bool.false_eq_true,ite_false] using
      height_root_corrected_model false heightTwoInput hf2.1 hf2.2.1
  have h3 : Nonempty (heightThreeResult.corrected.Realizes 8 unitBases 2048 unitScale
      (heightCorrectedFunction true heightThreeInput)) := by
    simpa only [heightThreeResult,heightRootJetCoefficients,ite_true] using
      height_root_corrected_model true heightThreeInput hf3.1 hf3.2.1
  have hy := heightParameterJets_meaning.2.2.2.2.2
  constructor
  · unfold heightLeftFunction
    simpa only [heightLeftJet,parameterOperations,sub_eq_add_neg] using
      H.mul (H.add (H.add hy (H.mul H.coordinate h0)) (H.neg h2)) height_derivative_model
  · unfold heightRightFunction
    simpa only [heightRightJet,parameterOperations,sub_eq_add_neg] using
      H.mul (H.add (H.add hy (H.mul H.coordinate h3)) (H.neg h2)) height_derivative_model

#print axioms height_integrand_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
