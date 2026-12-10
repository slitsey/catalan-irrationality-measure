module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign046Checks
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
theorem geometrySign046_physical (v : Fin 4 → ℝ) :
    value geometrySign046Source (List.ofFn v)=
      (geometrySign046Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).infinityHessian := by
  norm_num [value,monomial,geometrySign046Source,geometrySign046Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign046GradientRow : Fin 4 → List ℤ := ![geometrySign046Row1,geometrySign046Row2,geometrySign046Row3,geometrySign046Row4]
def geometrySign046GradientBound : Fin 4 → Bounds := ![geometrySign046Bound1,geometrySign046Bound2,geometrySign046Bound3,geometrySign046Bound4]
def geometrySign046GradientMass : Fin 4 → ℤ := ![geometrySign046Mass1,geometrySign046Mass2,geometrySign046Mass3,geometrySign046Mass4]
theorem geometrySign046_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign046Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign046Source geometrySign046Row0 geometrySign046GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign046Bound0 geometrySign046GradientBound geometrySign046GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign046Source_checked geometrySign046Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign046Derivative0_checked
    · exact geometrySign046Derivative1_checked
    · exact geometrySign046Derivative2_checked
    · exact geometrySign046Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign046Row1_checked.2
    · exact geometrySign046Row2_checked.2
    · exact geometrySign046Row3_checked.2
    · exact geometrySign046Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign046Sign_checked
#print axioms geometrySign046_physical
#print axioms geometrySign046_boxSign
end CatalanCore.Uniform.Root.G239.Curve
