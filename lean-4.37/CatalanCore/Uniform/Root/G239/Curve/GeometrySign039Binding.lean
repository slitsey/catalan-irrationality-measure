module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign039Checks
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
theorem geometrySign039_physical (v : Fin 4 → ℝ) :
    value geometrySign039Source (List.ofFn v)=
      (geometrySign039Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (2621443/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign039Source,geometrySign039Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign039GradientRow : Fin 4 → List ℤ := ![geometrySign039Row1,geometrySign039Row2,geometrySign039Row3,geometrySign039Row4]
def geometrySign039GradientBound : Fin 4 → Bounds := ![geometrySign039Bound1,geometrySign039Bound2,geometrySign039Bound3,geometrySign039Bound4]
def geometrySign039GradientMass : Fin 4 → ℤ := ![geometrySign039Mass1,geometrySign039Mass2,geometrySign039Mass3,geometrySign039Mass4]
theorem geometrySign039_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign039Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign039Source geometrySign039Row0 geometrySign039GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign039Bound0 geometrySign039GradientBound geometrySign039GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign039Source_checked geometrySign039Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign039Derivative0_checked
    · exact geometrySign039Derivative1_checked
    · exact geometrySign039Derivative2_checked
    · exact geometrySign039Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign039Row1_checked.2
    · exact geometrySign039Row2_checked.2
    · exact geometrySign039Row3_checked.2
    · exact geometrySign039Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign039Sign_checked
#print axioms geometrySign039_physical
#print axioms geometrySign039_boxSign
end CatalanCore.Uniform.Root.G239.Curve
