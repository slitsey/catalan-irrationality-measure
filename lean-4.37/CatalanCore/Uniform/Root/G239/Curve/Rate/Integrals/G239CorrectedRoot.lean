module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.G239ComponentBound
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectedRootIdentity

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

 theorem family_corrected_root_error (t : NodeParameter) (input : RootInput)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (errorDen den : ℕ) (num : ℤ)
    (hcheck : correctionComponentCheck unitBases 2048 unitScale 232 unitNormalized
      familyParameterJets input errorDen num den=true)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (y : ℂ)
    (hroot : Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) y
      (pathRootCoefficients input (familyData t) s)=0)
    (hclose : ‖y-inputFunction input.approximation s‖≤1/(input.radiusDenominator:ℝ)) :
    ‖y-(inputFunction input.approximation s-(familyCorrectionTerms t input s).getD 0 0)‖≤
      1/(errorDen:ℝ) := by
  obtain ⟨hU,hJ,h0,h1,h2,h3,h4,hF,hS,hr,he,hd,herr,hInt⟩ := correctionCheck_conditions hcheck
  obtain ⟨η,hη,hvalues⟩ := exists_family_parameter_values t
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  have heq : (s:ℂ)=1/2+(z+z⁻¹)/4 := by
    push_cast at hcoord
    linear_combination -hcoord
  have hval (i : ℕ) : ((correctionFunctions input).getD i (fun _ _ => 0)) η z=
      (familyCorrectionTerms t input s).getD i 0 := by
    have hh := congrArg (fun xs : List ℂ => xs.getD i 0)
      (correctionFunctions_coordinate t input hU hJ hbitsU hbitsJ η hvalues s z hz heq)
    change ((correctionFunctions input).map (fun f => f η z)).getD i
      ((fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z) (fun _ _ => 0)) = _ at hh
    exact (List.getD_map (correctionFunctions input) (fun _ _ => 0) (fun (f : (Fin 8 → ℝ) → ℂ → ℂ) => f η z)).symm.trans hh
  let ts := correctionJets unitBases 2048 unitScale unitNormalized familyParameterJets input
  let p := rootTerm unitBases unitScale ts
  have hf (i : ℕ) (hi : (p i).fineCheck 2048=true) :
      ‖(familyCorrectionTerms t input s).getD i 0‖≤((p i).fineBound unitBases 2048 unitScale:ℝ)/unitScale := by
    obtain ⟨hm⟩ := correctionFunctionTerm_meaning input hU hJ i
    rw [← hval i]
    exact hm.norm_le_fineBound (by decide) (by decide) (by decide) unitScale_pos hS hi η hη z hz
  have hc (i : ℕ) (hi : (p i).coarseCheck 2048=true) :
      ‖(familyCorrectionTerms t input s).getD i 0‖≤((p i).coarseBound unitBases 2048 unitScale:ℝ)/unitScale := by
    obtain ⟨hm⟩ := correctionFunctionTerm_meaning input hU hJ i
    rw [← hval i]
    exact hm.norm_le_coarseBound hS
      (Powers.value_pos unitBases _ (by decide) (by decide) (by decide) unitScale_pos) hi η hη z hz
  have hbound := corrected_root_error (A:=(familyCorrectionTerms t input s).getD 0 0) (by positivity : (0:ℝ)≤1/(input.radiusDenominator:ℝ))
    hclose (hf 1 h1) (hc 2 h2) (hc 3 h3) (hc 4 h4)
  have halg := pathRoot_preconditioned_identity t input s y hroot
  have hterms : familyCorrectionTerms t input s=
      [inputFunction input.inverse s*pathRootTaylor input (familyData t) s 0,
       1-inputFunction input.inverse s*pathRootTaylor input (familyData t) s 1,
       inputFunction input.inverse s*pathRootTaylor input (familyData t) s 2,
       inputFunction input.inverse s*pathRootTaylor input (familyData t) s 3,
       inputFunction input.inverse s*pathRootTaylor input (familyData t) s 4,
       (familyCorrectionTerms t input s).getD 5 0] := by
    simp only [familyCorrectionTerms,correctionTerms,rootTerms,pathRootTaylor,pathRootCoefficients,
      List.getD_cons_zero,List.getD_cons_succ,scalarOperations,Operations.integer,
      Powers.value,GaussianInt.toComplex_def']
    norm_num <;> simp only [sub_eq_add_neg]
  have halg' : (familyCorrectionTerms t input s).getD 0 0+
      (1-(familyCorrectionTerms t input s).getD 1 0)*(y-inputFunction input.approximation s)+
      (familyCorrectionTerms t input s).getD 2 0*(y-inputFunction input.approximation s)^2+
      (familyCorrectionTerms t input s).getD 3 0*(y-inputFunction input.approximation s)^3+
      (familyCorrectionTerms t input s).getD 4 0*(y-inputFunction input.approximation s)^4=0 := by
    rw [hterms]
    exact halg
  have hbnd := hbound halg'
  have hratio := correction_error_ratio ((p 1).fineBound unitBases 2048 unitScale)
    ((p 2).coarseBound unitBases 2048 unitScale) ((p 3).coarseBound unitBases 2048 unitScale)
    ((p 4).coarseBound unitBases 2048 unitScale) input.radiusDenominator unitScale errorDen hr hS he herr
  convert hbnd.trans hratio using 1 <;> congr 1 <;> ring

#print axioms family_corrected_root_error
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals



