module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign001Checks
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
theorem geometrySign001_physical (v : Fin 4 → ℝ) :
    value geometrySign001Source (List.ofFn v)=
      (geometrySign001Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-5359277/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign001Source,geometrySign001Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign001GradientRow : Fin 4 → List ℤ := ![geometrySign001Row1,geometrySign001Row2,geometrySign001Row3,geometrySign001Row4]
def geometrySign001GradientBound : Fin 4 → Bounds := ![geometrySign001Bound1,geometrySign001Bound2,geometrySign001Bound3,geometrySign001Bound4]
def geometrySign001GradientMass : Fin 4 → ℤ := ![geometrySign001Mass1,geometrySign001Mass2,geometrySign001Mass3,geometrySign001Mass4]
theorem geometrySign001_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign001Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign001Source geometrySign001Row0 geometrySign001GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign001Bound0 geometrySign001GradientBound geometrySign001GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign001Source_checked geometrySign001Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign001Derivative0_checked
    · exact geometrySign001Derivative1_checked
    · exact geometrySign001Derivative2_checked
    · exact geometrySign001Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign001Row1_checked.2
    · exact geometrySign001Row2_checked.2
    · exact geometrySign001Row3_checked.2
    · exact geometrySign001Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign001Sign_checked
#print axioms geometrySign001_physical
#print axioms geometrySign001_boxSign
end CatalanCore.Uniform.Root.G239.Curve
