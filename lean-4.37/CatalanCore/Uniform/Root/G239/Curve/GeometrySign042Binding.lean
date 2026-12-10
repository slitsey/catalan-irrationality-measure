module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign042Checks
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
theorem geometrySign042_physical (v : Fin 4 → ℝ) :
    value geometrySign042Source (List.ofFn v)=
      (geometrySign042Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (6291459/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign042Source,geometrySign042Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign042GradientRow : Fin 4 → List ℤ := ![geometrySign042Row1,geometrySign042Row2,geometrySign042Row3,geometrySign042Row4]
def geometrySign042GradientBound : Fin 4 → Bounds := ![geometrySign042Bound1,geometrySign042Bound2,geometrySign042Bound3,geometrySign042Bound4]
def geometrySign042GradientMass : Fin 4 → ℤ := ![geometrySign042Mass1,geometrySign042Mass2,geometrySign042Mass3,geometrySign042Mass4]
theorem geometrySign042_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign042Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign042Source geometrySign042Row0 geometrySign042GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign042Bound0 geometrySign042GradientBound geometrySign042GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign042Source_checked geometrySign042Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign042Derivative0_checked
    · exact geometrySign042Derivative1_checked
    · exact geometrySign042Derivative2_checked
    · exact geometrySign042Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign042Row1_checked.2
    · exact geometrySign042Row2_checked.2
    · exact geometrySign042Row3_checked.2
    · exact geometrySign042Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign042Sign_checked
#print axioms geometrySign042_physical
#print axioms geometrySign042_boxSign
end CatalanCore.Uniform.Root.G239.Curve
