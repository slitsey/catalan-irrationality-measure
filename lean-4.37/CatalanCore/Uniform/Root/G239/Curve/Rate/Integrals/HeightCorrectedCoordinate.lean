module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedModels
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightRootCoordinate
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.HeightCorrectedValues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticPhysicalPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem height_corrected_function_coordinate (active : Bool) (input : RootInput)
    (hU : input.approximation.valid=true) (hJ : input.inverse.valid=true)
    (hbitsU : input.approximation.bits=0) (hbitsJ : input.inverse.bits=0)
    (t : NodeParameter) (η : Fin 8 → ℝ) (z : ℂ) (s : ℝ) (hz : ‖z‖=1)
    (hcoord : (z+z⁻¹)/4=((s-1/2 : ℝ) : ℂ))
    (hv0 : heightParameterFunctions.v0 η z=((familyData t).v 0 : ℂ))
    (hv1 : heightParameterFunctions.v1 η z=((familyData t).v 1 : ℂ))
    (hv2 : heightParameterFunctions.v2 η z=((familyData t).v 2 : ℂ))
    (hv3 : heightParameterFunctions.v3 η z=((familyData t).v 3 : ℂ))
    (hw : heightParameterFunctions.w η z=(familyData t).w)
    (hy : heightParameterFunctions.yw η z=(familyData t).yw) :
    heightCorrectedFunction active input η z=heightCorrectedValue active input t s := by
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hcs := height_root_functions_coordinate active t η z s hcoord hv0 hv1 hv2 hv3 hw hy
  have hpU := circleInput_coordinate input.approximation hU hbitsU s z hz hcoord
  have hpJ := circleInput_coordinate input.inverse hJ hbitsJ s z hz hcoord
  have hterms := quadraticRootTerms_relates H hcs
    (U:=fun (_ : Fin 8 → ℝ) z => circleInput input.approximation z)
    (J:=fun (_ : Fin 8 → ℝ) z => circleInput input.inverse z)
    (V:=inputFunction input.approximation s) (K:=inputFunction input.inverse s) hpU hpJ
  have he := H.getD hterms (H.integer 0) 0
  have htaylor :
      (Program.shiftedQuartic (scalarOperations unitBases ((s-1/2 : ℝ) : ℂ))
        (heightPathCoefficients active (familyData t) s) (inputFunction input.approximation s)).getD 0
          ((scalarOperations unitBases ((s-1/2 : ℝ) : ℂ)).integer 0)=
        heightPathRootTaylor active input (familyData t) s 0 := rfl
  have he0 : rootFunctionTerm (heightRootTermFunctions active input) 0 η z=
      inputFunction input.inverse s*heightPathRootTaylor active input (familyData t) s 0 := by
    exact he
  rw [heightCorrectedFunction,heightCorrectedValue,hpU,he0]

theorem height_derivative_function_coordinate (t : NodeParameter) (η : Fin 8 → ℝ)
    (z : ℂ) (s : ℝ) (hcoord : (z+z⁻¹)/4=((s-1/2 : ℝ) : ℂ))
    (hw : heightParameterFunctions.w η z=(familyData t).w) :
    heightDerivativeFunction η z=nodePathDerivative (-2) (1/2) (familyData t).w s := by
  have H := parameterOperations_evaluate 8 unitBases η z
  rw [hcoord] at H
  have hd := quadraticDerivative_relates H
    (a:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (-2 : ℂ))
    (b:=fun (_ : Fin 8 → ℝ) (_ : ℂ) => (1/2 : ℂ))
    (w:=heightParameterFunctions.w) (a':=(-2 : ℂ)) (b':=(1/2 : ℂ))
    (w':=(familyData t).w) rfl rfl hw
  have he := scalar_quadratic_derivative unitBases (-2) (1/2) s (familyData t).w
  norm_num at hd he
  exact hd.trans he

#print axioms height_corrected_function_coordinate
#print axioms height_derivative_function_coordinate
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals


