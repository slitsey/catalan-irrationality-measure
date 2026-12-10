module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightQuadraticMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticRootMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootModelNorms
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

def heightRootJetCoefficients (active : Bool) : List Jet :=
  if active then heightTransformedJets else heightRegularJets

noncomputable def heightRootFunctions (active : Bool) : List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  if active then heightTransformedFunctions else heightRegularFunctions

noncomputable def heightRootTermFunctions (active : Bool) (input : RootInput) :
    List ((Fin 8 → ℝ) → ℂ → ℂ) :=
  quadraticRootTerms (parameterOperations 8 unitBases) (heightRootFunctions active)
    (fun _ z => circleInput input.approximation z) (fun _ z => circleInput input.inverse z)

theorem height_input_model (p : Kernel.Poly) (hp : p.valid=true) :
    Nonempty ((Jet.constant 8 unitBases unitScale (Poly.input 2048 p ⟨1,0,0,1⟩)).Realizes
      8 unitBases 2048 unitScale (fun _ z => circleInput p z)) := by
  have hm : Realizes unitBases 2048 (Poly.input 2048 p ⟨1,0,0,1⟩) (circleInput p) := by
    refine (realizes_input unitBases 2048 p ⟨1,0,0,1⟩ (by decide) hp).congr ?_
    intro z hz
    simp [circleInput,Powers.value,unitBases]
  exact ⟨Jet.Realizes.constant 8 hm
    (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) unitScale_pos⟩

theorem height_root_term_models (active : Bool) (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (quadraticRootTerms (sharpOperations 8 unitBases 2048 unitScale 32)
        (heightRootJetCoefficients active)
        (Jet.constant 8 unitBases unitScale (Poly.input 2048 input.approximation ⟨1,0,0,1⟩))
        (Jet.constant 8 unitBases unitScale (Poly.input 2048 input.inverse ⟨1,0,0,1⟩)))
      (heightRootTermFunctions active input) := by
  have H := sharpOperations_relates 8 unitBases 2048 unitScale 32
    (by decide) (by decide) (by decide) unitScale_pos rfl unitScale_pos
  have hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (heightRootJetCoefficients active) (heightRootFunctions active) := by
    cases active
    · exact height_quadratic_models.2
    · exact height_quadratic_models.1
  exact quadraticRootTerms_relates H hm
    (height_input_model input.approximation hU) (height_input_model input.inverse hJ)

#print axioms height_root_term_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
