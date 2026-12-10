module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign048Checks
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
theorem geometrySign048_physical (v : Fin 4 → ℝ) :
    value geometrySign048Source (List.ofFn v)=
      (geometrySign048Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).N2Real (-1) := by
  norm_num [value,monomial,geometrySign048Source,geometrySign048Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign048GradientRow : Fin 4 → List ℤ := ![geometrySign048Row1,geometrySign048Row2,geometrySign048Row3,geometrySign048Row4]
def geometrySign048GradientBound : Fin 4 → Bounds := ![geometrySign048Bound1,geometrySign048Bound2,geometrySign048Bound3,geometrySign048Bound4]
def geometrySign048GradientMass : Fin 4 → ℤ := ![geometrySign048Mass1,geometrySign048Mass2,geometrySign048Mass3,geometrySign048Mass4]
theorem geometrySign048_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign048Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign048Source geometrySign048Row0 geometrySign048GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign048Bound0 geometrySign048GradientBound geometrySign048GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign048Source_checked geometrySign048Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign048Derivative0_checked
    · exact geometrySign048Derivative1_checked
    · exact geometrySign048Derivative2_checked
    · exact geometrySign048Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign048Row1_checked.2
    · exact geometrySign048Row2_checked.2
    · exact geometrySign048Row3_checked.2
    · exact geometrySign048Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign048Sign_checked
#print axioms geometrySign048_physical
#print axioms geometrySign048_boxSign
end CatalanCore.Uniform.Root.G239.Curve
