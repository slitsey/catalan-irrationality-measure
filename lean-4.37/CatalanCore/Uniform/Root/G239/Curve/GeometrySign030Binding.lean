module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign030Checks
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
theorem geometrySign030_physical (v : Fin 4 → ℝ) :
    value geometrySign030Source (List.ofFn v)=
      (geometrySign030Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (943723/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign030Source,geometrySign030Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign030GradientRow : Fin 4 → List ℤ := ![geometrySign030Row1,geometrySign030Row2,geometrySign030Row3,geometrySign030Row4]
def geometrySign030GradientBound : Fin 4 → Bounds := ![geometrySign030Bound1,geometrySign030Bound2,geometrySign030Bound3,geometrySign030Bound4]
def geometrySign030GradientMass : Fin 4 → ℤ := ![geometrySign030Mass1,geometrySign030Mass2,geometrySign030Mass3,geometrySign030Mass4]
theorem geometrySign030_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign030Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign030Source geometrySign030Row0 geometrySign030GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign030Bound0 geometrySign030GradientBound geometrySign030GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign030Source_checked geometrySign030Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign030Derivative0_checked
    · exact geometrySign030Derivative1_checked
    · exact geometrySign030Derivative2_checked
    · exact geometrySign030Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign030Row1_checked.2
    · exact geometrySign030Row2_checked.2
    · exact geometrySign030Row3_checked.2
    · exact geometrySign030Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign030Sign_checked
#print axioms geometrySign030_physical
#print axioms geometrySign030_boxSign
end CatalanCore.Uniform.Root.G239.Curve
