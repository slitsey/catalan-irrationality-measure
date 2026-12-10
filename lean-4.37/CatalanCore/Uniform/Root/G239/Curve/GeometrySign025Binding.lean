module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign025Checks
public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues
public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitSound
public import CatalanCore.Uniform.Root.G239.Curve.DenseGradientSign
@[expose] public section
set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem AlgebraicData
theorem geometrySign025_physical (v : Fin 4 → ℝ) :
    value geometrySign025Source (List.ofFn v)=
      (geometrySign025Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (3147/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign025Source,geometrySign025Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign025GradientRow : Fin 4 → List ℤ := ![geometrySign025Row1,geometrySign025Row2,geometrySign025Row3,geometrySign025Row4]
def geometrySign025GradientBound : Fin 4 → Bounds := ![geometrySign025Bound1,geometrySign025Bound2,geometrySign025Bound3,geometrySign025Bound4]
def geometrySign025GradientMass : Fin 4 → ℤ := ![geometrySign025Mass1,geometrySign025Mass2,geometrySign025Mass3,geometrySign025Mass4]
theorem geometrySign025_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign025Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign025Source geometrySign025Row0 geometrySign025GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign025Bound0 geometrySign025GradientBound geometrySign025GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign025Source_checked geometrySign025Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign025Derivative0_checked
    · exact geometrySign025Derivative1_checked
    · exact geometrySign025Derivative2_checked
    · exact geometrySign025Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign025Row1_checked.2
    · exact geometrySign025Row2_checked.2
    · exact geometrySign025Row3_checked.2
    · exact geometrySign025Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign025Sign_checked
#print axioms geometrySign025_physical
#print axioms geometrySign025_boxSign
end CatalanCore.Uniform.Root.G239.Curve
