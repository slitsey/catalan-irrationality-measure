module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightSourceMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

def heightSourceJets : List (List Jet) :=
  Program.sourceCoefficients (sharpOperations 8 unitBases 2048 unitScale 32)
    (normalizedJets unitBases unitScale unitNormalized)
    heightParameterJets.v0 heightParameterJets.v1 heightParameterJets.v2 heightParameterJets.v3

noncomputable def heightSourceFunctions : List (List ((Fin 8 → ℝ) → ℂ → ℂ)) :=
  Program.sourceCoefficients (parameterOperations 8 unitBases) normalizedFunctions
    heightParameterFunctions.v0 heightParameterFunctions.v1 heightParameterFunctions.v2 heightParameterFunctions.v3

def heightTransformedJets : List Jet :=
  let o := sharpOperations 8 unitBases 2048 unitScale 32
  quadraticTransformed o heightSourceJets
    (Jet.constant 8 unitBases unitScale (Poly.constant (-2,0)))
    (Jet.constant 8 unitBases unitScale (Poly.constant (1,0) ⟨1,0,0,0⟩))
    heightParameterJets.w heightParameterJets.yw

def heightRegularJets : List Jet :=
  let o := sharpOperations 8 unitBases 2048 unitScale 32
  quadraticRegular o heightSourceJets
    (Jet.constant 8 unitBases unitScale (Poly.constant (-2,0)))
    (Jet.constant 8 unitBases unitScale (Poly.constant (1,0) ⟨1,0,0,0⟩)) heightParameterJets.w

noncomputable def heightTransformedFunctions : List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  quadraticTransformed (parameterOperations 8 unitBases) heightSourceFunctions
    (fun _ _ => -2) (fun _ _ => 1/2) heightParameterFunctions.w heightParameterFunctions.yw

noncomputable def heightRegularFunctions : List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  quadraticRegular (parameterOperations 8 unitBases) heightSourceFunctions
    (fun _ _ => -2) (fun _ _ => 1/2) heightParameterFunctions.w

theorem height_quadratic_models :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      heightTransformedJets heightTransformedFunctions ∧
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      heightRegularJets heightRegularFunctions := by
  have ha : 0<unitBases.a := by decide
  have hb : 0<unitBases.b := by decide
  have hc : 0<unitBases.c := by decide
  have hd : 0<unitBases.d := unitScale_pos
  let H := sharpOperations_relates 8 unitBases 2048 unitScale 32 ha hb hc hd rfl unitScale_pos
  have hA : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (-2,0))).Realizes
      8 unitBases 2048 unitScale (fun _ _ => -2)) := by
    simpa [sharpOperations,Jet.operations,parameterOperations,constantValue,Powers.value,unitBases,GaussianInt.toComplex_def'] using
      H.constant (-2,0) ⟨0,0,0,0⟩
  have hB : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (1,0) ⟨1,0,0,0⟩)).Realizes
      8 unitBases 2048 unitScale (fun _ _ => 1/2)) := by
    simpa [sharpOperations,Jet.operations,parameterOperations,constantValue,Powers.value,unitBases,GaussianInt.toComplex_def'] using
      H.constant (1,0) ⟨1,0,0,0⟩
  obtain ⟨_,_,_,_,hw,hy⟩ := heightParameterJets_meaning
  exact ⟨quadraticTransformed_relates H hA hB hw hy height_source_meaning,
    quadraticRegular_relates H hA hB hw height_source_meaning⟩

#print axioms height_quadratic_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
