module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign026Checks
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
theorem geometrySign026_physical (v : Fin 4 → ℝ) :
    value geometrySign026Source (List.ofFn v)=
      (geometrySign026Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (3147/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign026Source,geometrySign026Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign026GradientRow : Fin 4 → List ℤ := ![geometrySign026Row1,geometrySign026Row2,geometrySign026Row3,geometrySign026Row4]
def geometrySign026GradientBound : Fin 4 → Bounds := ![geometrySign026Bound1,geometrySign026Bound2,geometrySign026Bound3,geometrySign026Bound4]
def geometrySign026GradientMass : Fin 4 → ℤ := ![geometrySign026Mass1,geometrySign026Mass2,geometrySign026Mass3,geometrySign026Mass4]
theorem geometrySign026_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign026Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign026Source geometrySign026Row0 geometrySign026GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign026Bound0 geometrySign026GradientBound geometrySign026GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign026Source_checked geometrySign026Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign026Derivative0_checked
    · exact geometrySign026Derivative1_checked
    · exact geometrySign026Derivative2_checked
    · exact geometrySign026Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign026Row1_checked.2
    · exact geometrySign026Row2_checked.2
    · exact geometrySign026Row3_checked.2
    · exact geometrySign026Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign026Sign_checked
#print axioms geometrySign026_physical
#print axioms geometrySign026_boxSign
end CatalanCore.Uniform.Root.G239.Curve
