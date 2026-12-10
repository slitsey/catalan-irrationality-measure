module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.DataBindings
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootCheckFacts
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ArithmeticMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Coefficients

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.Direct
open Polynomial

noncomputable def normalizedFunctions : NormalizedData ((Fin 8 → ℝ) → ℂ → ℂ) :=
  ⟨(fun _ _ => AlgebraicData.a1 g239),(fun _ _ => AlgebraicData.a2 g239),
    (fun _ _ => AlgebraicData.a3 g239),(fun _ _ => AlgebraicData.b1 g239),(fun _ _ => AlgebraicData.b2 g239)⟩

noncomputable def circleInput (p : Kernel.Poly) (z : ℂ) : ℂ :=
  (Packed.kernelPolynomial p).eval₂ GaussianInt.toComplex z/(2*(unitScale:ℂ))/z^p.pole

private theorem unitBases_positive : 0<unitBases.a ∧ 0<unitBases.b ∧ 0<unitBases.c ∧ 0<unitBases.d :=
  ⟨by decide,by decide,by decide,unitScale_pos⟩

private theorem normalized_poly_meaning :
    Realizes unitBases 2048 unitNormalized.a1 (fun _ => (AlgebraicData.a1 g239:ℂ)) ∧
    Realizes unitBases 2048 unitNormalized.a2 (fun _ => (AlgebraicData.a2 g239:ℂ)) ∧
    Realizes unitBases 2048 unitNormalized.a3 (fun _ => (AlgebraicData.a3 g239:ℂ)) ∧
    Realizes unitBases 2048 unitNormalized.b1 (fun _ => (AlgebraicData.b1 g239:ℂ)) ∧
    Realizes unitBases 2048 unitNormalized.b2 (fun _ => (AlgebraicData.b2 g239:ℂ)) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert realizes_constant unitBases 2048 (89,0) ⟨3,0,1,0⟩ using 1 <;>
      norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',AlgebraicData.a1,g239]
  · convert realizes_constant unitBases 2048 (15,0) ⟨2,0,1,0⟩ using 1 <;>
      norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',AlgebraicData.a2,g239]
  · convert realizes_constant unitBases 2048 (315,0) ⟨3,0,1,0⟩ using 1 <;>
      norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',AlgebraicData.a3,g239]
  · convert realizes_constant unitBases 2048 (35,0) ⟨3,0,1,0⟩ using 1 <;>
      norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',AlgebraicData.b1,g239]
  · convert realizes_constant unitBases 2048 (3,0) ⟨1,0,1,0⟩ using 1 <;>
      norm_num [unitNormalized,unitBases,Powers.value,GaussianInt.toComplex_def',AlgebraicData.b2,g239]

theorem rootJets_meaning (input : RootInput) (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (rootJets unitBases 2048 unitScale unitNormalized familyParameterJets input)
      (rootTerms (parameterOperations 8 unitBases) normalizedFunctions
        (parameterFunctions unitBases unitCentre familyDelta).v0
        (parameterFunctions unitBases unitCentre familyDelta).v1
        (parameterFunctions unitBases unitCentre familyDelta).v2
        (parameterFunctions unitBases unitCentre familyDelta).v3
        (parameterFunctions unitBases unitCentre familyDelta).w
        (parameterFunctions unitBases unitCentre familyDelta).yw
        (fun _ z => circleInput input.approximation z) (fun _ z => circleInput input.inverse z) input.transformed) := by
  obtain ⟨ha,hb,hc,hd⟩ := unitBases_positive
  let H := jetOperations_relates 8 unitBases 2048 unitScale ha hb hc hd rfl unitScale_pos
  obtain ⟨h1,h2,h3,hb1,hb2⟩ := normalized_poly_meaning
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := parameterJets_meaning unitBases 2048 unitScale unitCentre familyDelta ha hb hc hd unitScale_pos
  have hu : Realizes unitBases 2048 (Poly.input 2048 input.approximation ⟨1,0,0,1⟩) (circleInput input.approximation) := by
    refine (realizes_input unitBases 2048 input.approximation ⟨1,0,0,1⟩ (by decide) hU).congr ?_
    intro z hz
    simp [circleInput,Powers.value,unitBases]
  have hj : Realizes unitBases 2048 (Poly.input 2048 input.inverse ⟨1,0,0,1⟩) (circleInput input.inverse) := by
    refine (realizes_input unitBases 2048 input.inverse ⟨1,0,0,1⟩ (by decide) hJ).congr ?_
    intro z hz
    simp [circleInput,Powers.value,unitBases]
  exact H.rootTerms
    ⟨Jet.Realizes.constant 8 h1 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 h2 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 h3 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 hb1 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 hb2 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    hv0 hv1 hv2 hv3 hw hy
    ⟨Jet.Realizes.constant 8 hu (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 hj (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩ input.transformed

#print axioms rootJets_meaning
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
