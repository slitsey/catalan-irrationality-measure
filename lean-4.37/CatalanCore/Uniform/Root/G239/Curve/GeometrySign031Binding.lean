module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign031Checks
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
theorem geometrySign031_physical (v : Fin 4 → ℝ) :
    value geometrySign031Source (List.ofFn v)=
      (geometrySign031Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (943723/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign031Source,geometrySign031Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign031GradientRow : Fin 4 → List ℤ := ![geometrySign031Row1,geometrySign031Row2,geometrySign031Row3,geometrySign031Row4]
def geometrySign031GradientBound : Fin 4 → Bounds := ![geometrySign031Bound1,geometrySign031Bound2,geometrySign031Bound3,geometrySign031Bound4]
def geometrySign031GradientMass : Fin 4 → ℤ := ![geometrySign031Mass1,geometrySign031Mass2,geometrySign031Mass3,geometrySign031Mass4]
theorem geometrySign031_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign031Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign031Source geometrySign031Row0 geometrySign031GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign031Bound0 geometrySign031GradientBound geometrySign031GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign031Source_checked geometrySign031Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign031Derivative0_checked
    · exact geometrySign031Derivative1_checked
    · exact geometrySign031Derivative2_checked
    · exact geometrySign031Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign031Row1_checked.2
    · exact geometrySign031Row2_checked.2
    · exact geometrySign031Row3_checked.2
    · exact geometrySign031Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign031Sign_checked
#print axioms geometrySign031_physical
#print axioms geometrySign031_boxSign
end CatalanCore.Uniform.Root.G239.Curve
