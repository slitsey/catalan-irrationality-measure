module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign005Checks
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
theorem geometrySign005_physical (v : Fin 4 → ℝ) :
    value geometrySign005Source (List.ofFn v)=
      (geometrySign005Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (6523/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign005Source,geometrySign005Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign005GradientRow : Fin 4 → List ℤ := ![geometrySign005Row1,geometrySign005Row2,geometrySign005Row3,geometrySign005Row4]
def geometrySign005GradientBound : Fin 4 → Bounds := ![geometrySign005Bound1,geometrySign005Bound2,geometrySign005Bound3,geometrySign005Bound4]
def geometrySign005GradientMass : Fin 4 → ℤ := ![geometrySign005Mass1,geometrySign005Mass2,geometrySign005Mass3,geometrySign005Mass4]
theorem geometrySign005_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign005Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign005Source geometrySign005Row0 geometrySign005GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign005Bound0 geometrySign005GradientBound geometrySign005GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign005Source_checked geometrySign005Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign005Derivative0_checked
    · exact geometrySign005Derivative1_checked
    · exact geometrySign005Derivative2_checked
    · exact geometrySign005Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign005Row1_checked.2
    · exact geometrySign005Row2_checked.2
    · exact geometrySign005Row3_checked.2
    · exact geometrySign005Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign005Sign_checked
#print axioms geometrySign005_physical
#print axioms geometrySign005_boxSign
end CatalanCore.Uniform.Root.G239.Curve
