module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign047Checks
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
theorem geometrySign047_physical (v : Fin 4 → ℝ) :
    value geometrySign047Source (List.ofFn v)=
      (geometrySign047Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).oneBranchDerivative := by
  norm_num [value,monomial,geometrySign047Source,geometrySign047Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign047GradientRow : Fin 4 → List ℤ := ![geometrySign047Row1,geometrySign047Row2,geometrySign047Row3,geometrySign047Row4]
def geometrySign047GradientBound : Fin 4 → Bounds := ![geometrySign047Bound1,geometrySign047Bound2,geometrySign047Bound3,geometrySign047Bound4]
def geometrySign047GradientMass : Fin 4 → ℤ := ![geometrySign047Mass1,geometrySign047Mass2,geometrySign047Mass3,geometrySign047Mass4]
theorem geometrySign047_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign047Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign047Source geometrySign047Row0 geometrySign047GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign047Bound0 geometrySign047GradientBound geometrySign047GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign047Source_checked geometrySign047Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign047Derivative0_checked
    · exact geometrySign047Derivative1_checked
    · exact geometrySign047Derivative2_checked
    · exact geometrySign047Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign047Row1_checked.2
    · exact geometrySign047Row2_checked.2
    · exact geometrySign047Row3_checked.2
    · exact geometrySign047Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign047Sign_checked
#print axioms geometrySign047_physical
#print axioms geometrySign047_boxSign
end CatalanCore.Uniform.Root.G239.Curve
