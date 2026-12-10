module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.G239RootMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyParameterMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.InputMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootStrict
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarLists

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV

noncomputable def pathRootCoefficients (input : RootInput) (d : AlgebraicData g239) (s : ℝ) : List ℂ :=
  let o := scalarOperations unitBases ((s-1/2:ℝ):ℂ)
  let cs := Program.sourceCoefficients o (algebraicNormalized g239) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  if input.transformed then Program.transformedCoefficients o cs d.w d.yw else Program.regularCoefficients o cs d.w

noncomputable def pathRootTaylor (input : RootInput) (d : AlgebraicData g239) (s : ℝ) (i : ℕ) : ℂ :=
  let o := scalarOperations unitBases ((s-1/2:ℝ):ℂ)
  (Program.shiftedQuartic o (pathRootCoefficients input d s) (inputFunction input.approximation s)).getD i (o.integer 0)

theorem pathRoot_newton_strict (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (t : NodeParameter) (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
    pathRootTaylor input (familyData t) s 1≠0 ∧
    ‖pathRootTaylor input (familyData t) s 0/pathRootTaylor input (familyData t) s 1‖<
      (1/2:ℝ)*(1/(input.radiusDenominator:ℝ)) ∧
    2*‖pathRootTaylor input (familyData t) s 2‖*(1/(input.radiusDenominator:ℝ))+
      3*‖pathRootTaylor input (familyData t) s 3‖*(1/(input.radiusDenominator:ℝ))^2+
      4*‖pathRootTaylor input (familyData t) s 4‖*(1/(input.radiusDenominator:ℝ))^3≤
        (1/2:ℝ)*‖pathRootTaylor input (familyData t) s 1‖ := by
  obtain ⟨hU,hJ⟩ := rootCheck_valid hcheck
  obtain ⟨η,hη,hvalues⟩ := exists_family_parameter_values t
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := hvalues z
  let pf := parameterFunctions unitBases unitCentre familyDelta
  let fs := rootTerms (parameterOperations 8 unitBases) normalizedFunctions
    pf.v0 pf.v1 pf.v2 pf.v3 pf.w pf.yw
    (fun _ z => circleInput input.approximation z) (fun _ z => circleInput input.inverse z) input.transformed
  have hm : List.Forall₂ (fun p f => Nonempty (p.Realizes 8 unitBases 2048 unitScale f))
      (rootJets unitBases 2048 unitScale unitNormalized familyParameterJets input) fs := rootJets_meaning input hU hJ
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hpU := circleInput_coordinate input.approximation hU hbitsU s z hz hcoord
  have hpJ := circleInput_coordinate input.inverse hJ hbitsJ s z hz hcoord
  have hterms := H.rootTerms
    (d:=normalizedFunctions) (e:=algebraicNormalized g239)
    (a0:=pf.v0) (a1:=pf.v1) (a2:=pf.v2) (a3:=pf.v3) (w:=pf.w) (yw:=pf.yw)
    (U:=fun _ z => circleInput input.approximation z) (J:=fun _ z => circleInput input.inverse z)
    (b0:=((familyData t).v 0:ℂ)) (b1:=((familyData t).v 1:ℂ))
    (b2:=((familyData t).v 2:ℂ)) (b3:=((familyData t).v 3:ℂ))
    (z:=(familyData t).w) (zw:=(familyData t).yw)
    (V:=inputFunction input.approximation s) (K:=inputFunction input.inverse s)
    rfl rfl rfl rfl rfl hv0 hv1 hv2 hv3 hw hy hpU hpJ input.transformed
  let o := scalarOperations unitBases ((s-1/2:ℝ):ℂ)
  let pts := rootTerms o (algebraicNormalized g239)
    ((familyData t).v 0) ((familyData t).v 1) ((familyData t).v 2) ((familyData t).v 3)
    (familyData t).w (familyData t).yw (inputFunction input.approximation s) (inputFunction input.inverse s) input.transformed
  have ho0 : o.integer 0=(0:ℂ) := by
    simpa only [Int.cast_zero] using scalar_integer unitBases ((s-1/2:ℝ):ℂ) 0
  have hzero : (fun (_ : Fin 8 → ℝ) (_ : ℂ) => (0:ℂ)) η z=o.integer 0 := ho0.symm
  have hmul (a b : ℂ) : o.mul a b=a*b := rfl
  have hadd (a b : ℂ) : o.add a b=a+b := rfl
  have hneg (a : ℂ) : o.neg a= -a := rfl
  have ho1 : o.integer 1=(1:ℂ) := by
    simpa only [Int.cast_one] using scalar_integer unitBases ((s-1/2:ℝ):ℂ) 1
  have he (i : ℕ) : rootFunctionTerm fs i η z=pts.getD i (o.integer 0) := H.getD hterms hzero i
  have he0 : rootFunctionTerm fs 0 η z=inputFunction input.inverse s*pathRootTaylor input (familyData t) s 0 := by
    simpa only [pts,rootTerms,List.getD_cons_zero,hmul,pathRootTaylor,pathRootCoefficients] using he 0
  have he1 : rootFunctionTerm fs 1 η z=1-inputFunction input.inverse s*pathRootTaylor input (familyData t) s 1 := by
    rw [sub_eq_add_neg]
    simpa only [pts,rootTerms,List.getD_cons_zero,List.getD_cons_succ,ho1,hmul,hadd,hneg,
      pathRootTaylor,pathRootCoefficients] using he 1
  have he2 : rootFunctionTerm fs 2 η z=inputFunction input.inverse s*pathRootTaylor input (familyData t) s 2 := by
    simpa only [pts,rootTerms,List.getD_cons_zero,List.getD_cons_succ,hmul,pathRootTaylor,pathRootCoefficients] using he 2
  have he3 : rootFunctionTerm fs 3 η z=inputFunction input.inverse s*pathRootTaylor input (familyData t) s 3 := by
    simpa only [pts,rootTerms,List.getD_cons_zero,List.getD_cons_succ,hmul,pathRootTaylor,pathRootCoefficients] using he 3
  have he4 : rootFunctionTerm fs 4 η z=inputFunction input.inverse s*pathRootTaylor input (familyData t) s 4 := by
    simpa only [pts,rootTerms,List.getD_cons_zero,List.getD_cons_succ,hmul,pathRootTaylor,pathRootCoefficients] using he 4
  have hbound := rootCheck_newton_of_models (by decide) (by decide) (by decide) unitScale_pos rfl hcheck fs hm η hη z hz
    _ _ _ _ _ (inputFunction input.inverse s) he0 he1 he2 he3 he4
  have hstrict := rootCheck_residual_strict_of_models (by decide) (by decide) (by decide) unitScale_pos rfl hcheck fs hm η hη z hz
    _ _ (inputFunction input.inverse s) he0 he1
  exact ⟨hbound.1,hstrict,hbound.2.2⟩

theorem pathRoot_newton_bounds (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (t : NodeParameter) (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
    pathRootTaylor input (familyData t) s 1≠0 ∧
    ‖pathRootTaylor input (familyData t) s 0/pathRootTaylor input (familyData t) s 1‖≤
      (1/2:ℝ)*(1/(input.radiusDenominator:ℝ)) ∧
    2*‖pathRootTaylor input (familyData t) s 2‖*(1/(input.radiusDenominator:ℝ))+
      3*‖pathRootTaylor input (familyData t) s 3‖*(1/(input.radiusDenominator:ℝ))^2+
      4*‖pathRootTaylor input (familyData t) s 4‖*(1/(input.radiusDenominator:ℝ))^3≤
        (1/2:ℝ)*‖pathRootTaylor input (familyData t) s 1‖ := by
  have hh := pathRoot_newton_strict input hcheck hbitsU hbitsJ t s hs
  exact ⟨hh.1,hh.2.1.le,hh.2.2⟩

#print axioms pathRoot_newton_strict
#print axioms pathRoot_newton_bounds
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
