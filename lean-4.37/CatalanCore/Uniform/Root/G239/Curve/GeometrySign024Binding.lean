module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign024Checks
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
theorem geometrySign024_physical (v : Fin 4 → ℝ) :
    value geometrySign024Source (List.ofFn v)=
      (geometrySign024Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (3147/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign024Source,geometrySign024Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign024GradientRow : Fin 4 → List ℤ := ![geometrySign024Row1,geometrySign024Row2,geometrySign024Row3,geometrySign024Row4]
def geometrySign024GradientBound : Fin 4 → Bounds := ![geometrySign024Bound1,geometrySign024Bound2,geometrySign024Bound3,geometrySign024Bound4]
def geometrySign024GradientMass : Fin 4 → ℤ := ![geometrySign024Mass1,geometrySign024Mass2,geometrySign024Mass3,geometrySign024Mass4]
theorem geometrySign024_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign024Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign024Source geometrySign024Row0 geometrySign024GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign024Bound0 geometrySign024GradientBound geometrySign024GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign024Source_checked geometrySign024Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign024Derivative0_checked
    · exact geometrySign024Derivative1_checked
    · exact geometrySign024Derivative2_checked
    · exact geometrySign024Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign024Row1_checked.2
    · exact geometrySign024Row2_checked.2
    · exact geometrySign024Row3_checked.2
    · exact geometrySign024Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign024Sign_checked
#print axioms geometrySign024_physical
#print axioms geometrySign024_boxSign
end CatalanCore.Uniform.Root.G239.Curve
