module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign009Checks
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
theorem geometrySign009_physical (v : Fin 4 → ℝ) :
    value geometrySign009Source (List.ofFn v)=
      (geometrySign009Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (1048627/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign009Source,geometrySign009Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign009GradientRow : Fin 4 → List ℤ := ![geometrySign009Row1,geometrySign009Row2,geometrySign009Row3,geometrySign009Row4]
def geometrySign009GradientBound : Fin 4 → Bounds := ![geometrySign009Bound1,geometrySign009Bound2,geometrySign009Bound3,geometrySign009Bound4]
def geometrySign009GradientMass : Fin 4 → ℤ := ![geometrySign009Mass1,geometrySign009Mass2,geometrySign009Mass3,geometrySign009Mass4]
theorem geometrySign009_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign009Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign009Source geometrySign009Row0 geometrySign009GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign009Bound0 geometrySign009GradientBound geometrySign009GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign009Source_checked geometrySign009Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign009Derivative0_checked
    · exact geometrySign009Derivative1_checked
    · exact geometrySign009Derivative2_checked
    · exact geometrySign009Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign009Row1_checked.2
    · exact geometrySign009Row2_checked.2
    · exact geometrySign009Row3_checked.2
    · exact geometrySign009Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign009Sign_checked
#print axioms geometrySign009_physical
#print axioms geometrySign009_boxSign
end CatalanCore.Uniform.Root.G239.Curve
