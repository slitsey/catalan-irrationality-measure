module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightJointFacts
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticPrepareFacts
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def heightCorrectedFunction (active : Bool) (input : RootInput)
    (η : Fin 8 → ℝ) (z : ℂ) : ℂ :=
  circleInput input.approximation z-rootFunctionTerm (heightRootTermFunctions active input) 0 η z

theorem height_root_corrected_model (active : Bool) (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true) :
    Nonempty ((quadraticRootPrepare unitBases 2048 unitScale 32 (heightRootJetCoefficients active)
      input 1000000 10000000000).corrected.Realizes 8 unitBases 2048 unitScale
        (heightCorrectedFunction active input)) := by
  unfold heightCorrectedFunction
  have H := sharpOperations_relates 8 unitBases 2048 unitScale 32
    (by decide) (by decide) (by decide) unitScale_pos rfl unitScale_pos
  have hm := height_root_term_models active input hU hJ
  have h0 := H.getD hm (H.integer 0) 0
  have hh := H.add (height_input_model input.approximation hU) (H.neg h0)
  simpa only [quadraticRootPrepare,heightCorrectedFunction,rootFunctionTerm,
    heightRootTermFunctions,quadraticRootTerms,List.getD_cons_zero,parameterOperations,sub_eq_add_neg] using hh

noncomputable def heightDerivativeFunction : (Fin 8 → ℝ) → ℂ → ℂ :=
  quadraticDerivative (parameterOperations 8 unitBases) (fun _ _ => -2) (fun _ _ => 1/2)
    heightParameterFunctions.w

theorem height_derivative_model :
    Nonempty (heightDerivativeJet.Realizes 8 unitBases 2048 unitScale heightDerivativeFunction) := by
  have H := sharpOperations_relates 8 unitBases 2048 unitScale 32
    (by decide) (by decide) (by decide) unitScale_pos rfl unitScale_pos
  have hA : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (-2,0))).Realizes
      8 unitBases 2048 unitScale (fun _ _ => -2)) := by
    simpa [sharpOperations,Jet.operations,parameterOperations,constantValue,Powers.value,unitBases,
      GaussianInt.toComplex_def'] using H.constant (-2,0) ⟨0,0,0,0⟩
  have hB : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (1,0) ⟨1,0,0,0⟩)).Realizes
      8 unitBases 2048 unitScale (fun _ _ => 1/2)) := by
    simpa [sharpOperations,Jet.operations,parameterOperations,constantValue,Powers.value,unitBases,
      GaussianInt.toComplex_def'] using H.constant (1,0) ⟨1,0,0,0⟩
  simpa only [heightDerivativeJet,heightDerivativeFunction] using
    quadraticDerivative_relates H hA hB heightParameterJets_meaning.2.2.2.2.1

#print axioms height_root_corrected_model
#print axioms height_derivative_model
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
