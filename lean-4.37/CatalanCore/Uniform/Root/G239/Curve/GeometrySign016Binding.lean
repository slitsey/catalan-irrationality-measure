module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign016Checks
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
theorem geometrySign016_physical (v : Fin 4 → ℝ) :
    value geometrySign016Source (List.ofFn v)=
      (geometrySign016Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (-2097157/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign016Source,geometrySign016Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign016GradientRow : Fin 4 → List ℤ := ![geometrySign016Row1,geometrySign016Row2,geometrySign016Row3,geometrySign016Row4]
def geometrySign016GradientBound : Fin 4 → Bounds := ![geometrySign016Bound1,geometrySign016Bound2,geometrySign016Bound3,geometrySign016Bound4]
def geometrySign016GradientMass : Fin 4 → ℤ := ![geometrySign016Mass1,geometrySign016Mass2,geometrySign016Mass3,geometrySign016Mass4]
theorem geometrySign016_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign016Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign016Source geometrySign016Row0 geometrySign016GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign016Bound0 geometrySign016GradientBound geometrySign016GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign016Source_checked geometrySign016Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign016Derivative0_checked
    · exact geometrySign016Derivative1_checked
    · exact geometrySign016Derivative2_checked
    · exact geometrySign016Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign016Row1_checked.2
    · exact geometrySign016Row2_checked.2
    · exact geometrySign016Row3_checked.2
    · exact geometrySign016Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign016Sign_checked
#print axioms geometrySign016_physical
#print axioms geometrySign016_boxSign
end CatalanCore.Uniform.Root.G239.Curve
