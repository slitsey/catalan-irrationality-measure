module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRelation
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.SharpOperationsSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.G239RootMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.Direct
theorem height_normalized_poly_meaning :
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

theorem height_source_meaning :
    List.Forall₂ (List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f)))
      (Program.sourceCoefficients (sharpOperations 8 unitBases 2048 unitScale 32)
        (normalizedJets unitBases unitScale unitNormalized)
        heightParameterJets.v0 heightParameterJets.v1 heightParameterJets.v2 heightParameterJets.v3)
      (Program.sourceCoefficients (parameterOperations 8 unitBases) normalizedFunctions
        heightParameterFunctions.v0 heightParameterFunctions.v1
        heightParameterFunctions.v2 heightParameterFunctions.v3) := by
  have ha : 0<unitBases.a := by decide
  have hb : 0<unitBases.b := by decide
  have hc : 0<unitBases.c := by decide
  have hd : 0<unitBases.d := unitScale_pos
  let H := sharpOperations_relates 8 unitBases 2048 unitScale 32 ha hb hc hd rfl unitScale_pos
  obtain ⟨h1,h2,h3,hb1,hb2⟩ := height_normalized_poly_meaning
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := heightParameterJets_meaning
  exact H.sourceCoefficients
    ⟨Jet.Realizes.constant 8 h1 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 h2 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 h3 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 hb1 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    ⟨Jet.Realizes.constant 8 hb2 (Powers.value_pos unitBases _ ha hb hc hd) unitScale_pos⟩
    hv0 hv1 hv2 hv3

#print axioms height_source_meaning
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
