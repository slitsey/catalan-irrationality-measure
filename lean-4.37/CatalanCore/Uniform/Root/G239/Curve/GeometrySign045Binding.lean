module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign045Checks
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
theorem geometrySign045_physical (v : Fin 4 → ℝ) :
    value geometrySign045Source (List.ofFn v)=
      (geometrySign045Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).zeroHessian := by
  norm_num [value,monomial,geometrySign045Source,geometrySign045Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign045GradientRow : Fin 4 → List ℤ := ![geometrySign045Row1,geometrySign045Row2,geometrySign045Row3,geometrySign045Row4]
def geometrySign045GradientBound : Fin 4 → Bounds := ![geometrySign045Bound1,geometrySign045Bound2,geometrySign045Bound3,geometrySign045Bound4]
def geometrySign045GradientMass : Fin 4 → ℤ := ![geometrySign045Mass1,geometrySign045Mass2,geometrySign045Mass3,geometrySign045Mass4]
theorem geometrySign045_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign045Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign045Source geometrySign045Row0 geometrySign045GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign045Bound0 geometrySign045GradientBound geometrySign045GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign045Source_checked geometrySign045Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign045Derivative0_checked
    · exact geometrySign045Derivative1_checked
    · exact geometrySign045Derivative2_checked
    · exact geometrySign045Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign045Row1_checked.2
    · exact geometrySign045Row2_checked.2
    · exact geometrySign045Row3_checked.2
    · exact geometrySign045Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign045Sign_checked
#print axioms geometrySign045_physical
#print axioms geometrySign045_boxSign
end CatalanCore.Uniform.Root.G239.Curve
