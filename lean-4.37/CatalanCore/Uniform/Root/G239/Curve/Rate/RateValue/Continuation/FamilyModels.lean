module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.GNV

theorem rateNormalized_poly_models :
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


noncomputable def rateNormalizedFunctions : NormalizedData ((Fin 4 → ℝ) → ℂ → ℂ) :=
  ⟨fun _ _ => AlgebraicData.a1 g239,fun _ _ => AlgebraicData.a2 g239,
    fun _ _ => AlgebraicData.a3 g239,fun _ _ => AlgebraicData.b1 g239,fun _ _ => AlgebraicData.b2 g239⟩

noncomputable def rateParameterFunctions : List ((Fin 4 → ℝ) → ℂ → ℂ) :=
  List.ofFn rateParameterFunction

theorem rateParameter_models :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 4 unitBases 2048 unitScale f))
      Arithmetic.Representative.parameters rateParameterFunctions := by
  change List.Forall₂ _ [Arithmetic.Representative.parameterJet 0,Arithmetic.Representative.parameterJet 1,
    Arithmetic.Representative.parameterJet 2,Arithmetic.Representative.parameterJet 3]
    [rateParameterFunction 0,rateParameterFunction 1,rateParameterFunction 2,rateParameterFunction 3]
  exact .cons (rateParameterJet_meaning 0) (.cons (rateParameterJet_meaning 1)
    (.cons (rateParameterJet_meaning 2) (.cons (rateParameterJet_meaning 3) .nil)))

theorem family_chart_models (k : Fin 4) (a h : Poly) (af hf : ℂ → ℂ)
    (ham : Realizes unitBases 2048 a af) (hhm : Realizes unitBases 2048 h hf)
    (power : ℕ) (U J : Kernel.Poly) (hU : U.valid=true) (hJ : J.valid=true) :
    List.Forall₂ (fun p f => Nonempty (p.Realizes 4 unitBases 2048 unitScale f))
      (valuesList (Arithmetic.rootValues 4 unitBases 2048 unitScale Arithmetic.Representative.normalized
        Arithmetic.Representative.parameters k a h power U J))
      (Source.chartTerms (parameterOperations 4 unitBases) rateNormalizedFunctions rateParameterFunctions
        k (fun _ => af) (fun _ => hf) power (fun _ => chartInput unitBases U) (fun _ => chartInput unitBases J)) := by
  obtain ⟨h1,h2,h3,hb1,hb2⟩ := rateNormalized_poly_models
  exact rootValues_models (by decide) (by decide) (by decide) (by decide : 0<unitScale) rfl (by decide) (by decide : 0<unitScale)
    _ _ _ _
    ⟨Jet.Realizes.constant 4 h1 (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) (by decide : 0<unitScale)⟩
    ⟨Jet.Realizes.constant 4 h2 (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) (by decide : 0<unitScale)⟩
    ⟨Jet.Realizes.constant 4 h3 (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) (by decide : 0<unitScale)⟩
    ⟨Jet.Realizes.constant 4 hb1 (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) (by decide : 0<unitScale)⟩
    ⟨Jet.Realizes.constant 4 hb2 (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) (by decide)) (by decide : 0<unitScale)⟩
    rateParameter_models a h af hf ham hhm k power U J hU hJ

#print axioms family_chart_models
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
