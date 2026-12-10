module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.G239CorrectionMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionFacts
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.PathContinuity
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootContinuity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set MeasureTheory
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

 theorem familyCorrectionTerms_continuous (t : NodeParameter) (input : RootInput) (i : ℕ) :
    Continuous (fun s => (familyCorrectionTerms t input s).getD i 0) := by
  let d := familyData t
  let a := algebraicNormalized CatalanCore.GNV.g239
  exact correctionTerms_path_continuous unitBases (fun s => ((s-1/2:ℝ):ℂ))
    ⟨fun _ => a.a1,fun _ => a.a2,fun _ => a.a3,fun _ => a.b1,fun _ => a.b2⟩
    (fun _ => (d.v 0:ℂ)) (fun _ => (d.v 1:ℂ)) (fun _ => (d.v 2:ℂ)) (fun _ => (d.v 3:ℂ))
    (fun _ => d.w) (fun _ => d.yw) (inputFunction input.approximation) (inputFunction input.inverse)
    input.transformed (Complex.continuous_ofReal.comp (continuous_id.sub continuous_const))
    continuous_const continuous_const continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_const continuous_const continuous_const continuous_const
    (inputFunction_continuous _) (inputFunction_continuous _) i

 theorem correctionFunctionTerm_meaning (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true) (i : ℕ) :
    Nonempty ((rootTerm unitBases unitScale
      (correctionJets unitBases 2048 unitScale unitNormalized familyParameterJets input) i).Realizes
        8 unitBases 2048 unitScale ((correctionFunctions input).getD i (fun _ _ => 0))) := by
  let H := jetOperations_relates 8 unitBases 2048 unitScale (by decide) (by decide) (by decide)
    unitScale_pos rfl unitScale_pos
  have hzero : Nonempty ((Jet.constant 8 unitBases unitScale (Poly.constant (0,0))).Realizes
      8 unitBases 2048 unitScale (fun _ _ => 0)) :=
    ⟨Jet.Realizes.constant 8 (realizes_zero unitBases 2048)
      (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) unitScale_pos⟩
  exact H.getD (correctionJets_meaning input hU hJ) hzero i

 theorem family_correction_integral_bound (t : NodeParameter) (input : RootInput)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (errorDen den : ℕ) (num : ℤ)
    (hcheck : correctionComponentCheck unitBases 2048 unitScale 232 unitNormalized
      familyParameterJets input errorDen num den=true) :
    232*(∫ s in (0:ℝ)..(1/2:ℝ), ((familyCorrectionTerms t input s).getD 5 0).re) ≤
      (num:ℝ)/(den:ℝ) := by
  obtain ⟨hU,hJ,_,_,_,_,_,hF,hS,_,_,hd,_,hInt⟩ := correctionCheck_conditions hcheck
  obtain ⟨η,hη,hvalues⟩ := exists_family_parameter_values t
  obtain ⟨hm⟩ := correctionFunctionTerm_meaning input hU hJ 5
  have hc : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ, ‖z‖=1 → (s:ℂ)=1/2+(z+z⁻¹)/4 →
      ((correctionFunctions input).getD 5 (fun _ _ => 0)) η z=
        (familyCorrectionTerms t input s).getD 5 0 := by
    intro s hs z hz he
    have hh := congrArg (fun xs : List ℂ => xs.getD 5 0)
      (correctionFunctions_coordinate t input hU hJ hbitsU hbitsJ η hvalues s z hz he)
    change ((correctionFunctions input).map (fun f => f η z)).getD 5 ((fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z) (fun _ _ => 0)) = _ at hh
    exact (List.getD_map (correctionFunctions input) (fun _ _ => 0) (fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z)).symm.trans hh
  have hI := jet_half_integral_bound hm (by decide) (by decide) (by decide) unitScale_pos
    hS hF η hη (fun s => (familyCorrectionTerms t input s).getD 5 0)
    (familyCorrectionTerms_continuous t input 5).continuousOn hc
  exact scaled_integral_limit _ _ num 232 unitScale den hS hd hI hInt

#print axioms familyCorrectionTerms_continuous
#print axioms correctionFunctionTerm_meaning
#print axioms family_correction_integral_bound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


