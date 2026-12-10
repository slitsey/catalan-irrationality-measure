module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign033Checks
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
theorem geometrySign033_physical (v : Fin 4 → ℝ) :
    value geometrySign033Source (List.ofFn v)=
      (geometrySign033Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (1048555/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign033Source,geometrySign033Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign033GradientRow : Fin 4 → List ℤ := ![geometrySign033Row1,geometrySign033Row2,geometrySign033Row3,geometrySign033Row4]
def geometrySign033GradientBound : Fin 4 → Bounds := ![geometrySign033Bound1,geometrySign033Bound2,geometrySign033Bound3,geometrySign033Bound4]
def geometrySign033GradientMass : Fin 4 → ℤ := ![geometrySign033Mass1,geometrySign033Mass2,geometrySign033Mass3,geometrySign033Mass4]
theorem geometrySign033_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign033Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign033Source geometrySign033Row0 geometrySign033GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign033Bound0 geometrySign033GradientBound geometrySign033GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign033Source_checked geometrySign033Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign033Derivative0_checked
    · exact geometrySign033Derivative1_checked
    · exact geometrySign033Derivative2_checked
    · exact geometrySign033Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign033Row1_checked.2
    · exact geometrySign033Row2_checked.2
    · exact geometrySign033Row3_checked.2
    · exact geometrySign033Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign033Sign_checked
#print axioms geometrySign033_physical
#print axioms geometrySign033_boxSign
end CatalanCore.Uniform.Root.G239.Curve
