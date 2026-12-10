module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign027Checks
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
theorem geometrySign027_physical (v : Fin 4 → ℝ) :
    value geometrySign027Source (List.ofFn v)=
      (geometrySign027Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (524291/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign027Source,geometrySign027Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign027GradientRow : Fin 4 → List ℤ := ![geometrySign027Row1,geometrySign027Row2,geometrySign027Row3,geometrySign027Row4]
def geometrySign027GradientBound : Fin 4 → Bounds := ![geometrySign027Bound1,geometrySign027Bound2,geometrySign027Bound3,geometrySign027Bound4]
def geometrySign027GradientMass : Fin 4 → ℤ := ![geometrySign027Mass1,geometrySign027Mass2,geometrySign027Mass3,geometrySign027Mass4]
theorem geometrySign027_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign027Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign027Source geometrySign027Row0 geometrySign027GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign027Bound0 geometrySign027GradientBound geometrySign027GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign027Source_checked geometrySign027Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign027Derivative0_checked
    · exact geometrySign027Derivative1_checked
    · exact geometrySign027Derivative2_checked
    · exact geometrySign027Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign027Row1_checked.2
    · exact geometrySign027Row2_checked.2
    · exact geometrySign027Row3_checked.2
    · exact geometrySign027Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign027Sign_checked
#print axioms geometrySign027_physical
#print axioms geometrySign027_boxSign
end CatalanCore.Uniform.Root.G239.Curve
