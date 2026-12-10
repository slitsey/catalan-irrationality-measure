module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootContinuity
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticListCondition
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV


theorem height_root_newton_bounds (active : Bool) (input : RootInput)
    (hcheck : (quadraticRootPrepare unitBases 2048 unitScale 32
      (heightRootJetCoefficients active) input 1000000 10000000000).checked=true)
    (t : NodeParameter) (s : ℝ) (hs : s∈Set.Icc (0 : ℝ) 1) :
    let T := heightPathRootTaylor active input (familyData t) s
    T 1≠0 ∧ ‖T 0/T 1‖<(1/2 : ℝ)*(1/(input.radiusDenominator : ℝ)) ∧
      2*‖T 2‖*(1/(input.radiusDenominator : ℝ))+
      3*‖T 3‖*(1/(input.radiusDenominator : ℝ))^2+
      4*‖T 4‖*(1/(input.radiusDenominator : ℝ))^3≤(1/2 : ℝ)*‖T 1‖ ∧
      ‖T 0/T 1‖<(1/2 : ℝ)*(1/1000000) ∧
      ∀ u : ℂ,‖u‖≤1/1000000 → T 0+T 1*u+T 2*u^2+T 3*u^3+T 4*u^4=0 →
        ‖u+inputFunction input.inverse s*T 0‖≤1/10000000000 := by
  have hf := hcheck
  simp only [quadraticRootPrepare,Bool.and_eq_true,beq_iff_eq,and_assoc] at hf
  obtain ⟨hU,hJ,hbitsU,hbitsJ,hcondition⟩ := hf
  obtain ⟨η,hη,hvalues⟩ := exists_height_parameter_values t
  obtain ⟨z,hz,hcoord⟩ := exists_path_coordinate s hs
  obtain ⟨hv0,hv1,hv2,hv3,hw,hy⟩ := hvalues z
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hcs := height_root_functions_coordinate active t η z s hcoord hv0 hv1 hv2 hv3 hw hy
  have hpU := circleInput_coordinate input.approximation hU hbitsU s z hz hcoord
  have hpJ := circleInput_coordinate input.inverse hJ hbitsJ s z hz hcoord
  have hterms := quadraticRootTerms_relates H hcs
    (U:=fun (_ : Fin 8 → ℝ) z => circleInput input.approximation z)
    (J:=fun (_ : Fin 8 → ℝ) z => circleInput input.inverse z)
    (V:=inputFunction input.approximation s) (K:=inputFunction input.inverse s) hpU hpJ
  let o := scalarOperations unitBases ((s-1/2 : ℝ) : ℂ)
  let pts := quadraticRootTerms o (heightPathCoefficients active (familyData t) s)
    (inputFunction input.approximation s) (inputFunction input.inverse s)
  let fs := heightRootTermFunctions active input
  have ho0 : o.integer 0=(0 : ℂ) := by simpa only [o,Int.cast_zero] using scalar_integer unitBases ((s-1/2 : ℝ) : ℂ) 0
  have ho1 : o.integer 1=(1 : ℂ) := by simpa only [o,Int.cast_one] using scalar_integer unitBases ((s-1/2 : ℝ) : ℂ) 1
  have he (i : ℕ) : rootFunctionTerm fs i η z=pts.getD i (o.integer 0) :=
    H.getD hterms (show (fun (_ : Fin 8 → ℝ) (_ : ℂ) => (0 : ℂ)) η z=o.integer 0 from ho0.symm) i
  have htaylor (i : ℕ) :
      (Program.shiftedQuartic o (heightPathCoefficients active (familyData t) s)
        (inputFunction input.approximation s)).getD i (o.integer 0)=
      heightPathRootTaylor active input (familyData t) s i := rfl
  have he0 : rootFunctionTerm fs 0 η z=inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 0 := by
    exact he 0
  have he1 : rootFunctionTerm fs 1 η z=1-inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 1 := by
    have hh := he 1
    change rootFunctionTerm fs 1 η z=o.integer 1+
      -(inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 1) at hh
    simpa only [ho1,sub_eq_add_neg] using hh
  have he2 : rootFunctionTerm fs 2 η z=inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 2 := by
    exact he 2
  have he3 : rootFunctionTerm fs 3 η z=inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 3 := by
    exact he 3
  have he4 : rootFunctionTerm fs 4 η z=inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 4 := by
    exact he 4
  have hb := quadratic_condition_of_list_models (by decide) (by decide) (by decide) unitScale_pos
    rfl unitScale_pos (sharpOperations 8 unitBases 2048 unitScale 32) (heightRootJetCoefficients active)
    (Jet.constant 8 unitBases unitScale (Poly.input 2048 input.approximation ⟨1,0,0,1⟩))
    (Jet.constant 8 unitBases unitScale (Poly.input 2048 input.inverse ⟨1,0,0,1⟩))
    fs hcondition (height_root_term_models active input hU hJ) η hη z hz
    _ _ _ _ _ (inputFunction input.inverse s) he0 he1 he2 he3 he4
  refine ⟨hb.1,hb.2.1,hb.2.2.1,hb.2.2.2.1,?_⟩
  intro u hu hroot
  apply hb.2.2.2.2 u hu
  linear_combination inputFunction input.inverse s*hroot

#print axioms height_root_newton_bounds
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


