module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign010Checks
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
theorem geometrySign010_physical (v : Fin 4 → ℝ) :
    value geometrySign010Source (List.ofFn v)=
      (geometrySign010Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (5513419/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign010Source,geometrySign010Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign010GradientRow : Fin 4 → List ℤ := ![geometrySign010Row1,geometrySign010Row2,geometrySign010Row3,geometrySign010Row4]
def geometrySign010GradientBound : Fin 4 → Bounds := ![geometrySign010Bound1,geometrySign010Bound2,geometrySign010Bound3,geometrySign010Bound4]
def geometrySign010GradientMass : Fin 4 → ℤ := ![geometrySign010Mass1,geometrySign010Mass2,geometrySign010Mass3,geometrySign010Mass4]
theorem geometrySign010_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign010Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign010Source geometrySign010Row0 geometrySign010GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign010Bound0 geometrySign010GradientBound geometrySign010GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign010Source_checked geometrySign010Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign010Derivative0_checked
    · exact geometrySign010Derivative1_checked
    · exact geometrySign010Derivative2_checked
    · exact geometrySign010Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign010Row1_checked.2
    · exact geometrySign010Row2_checked.2
    · exact geometrySign010Row3_checked.2
    · exact geometrySign010Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign010Sign_checked
#print axioms geometrySign010_physical
#print axioms geometrySign010_boxSign
end CatalanCore.Uniform.Root.G239.Curve
