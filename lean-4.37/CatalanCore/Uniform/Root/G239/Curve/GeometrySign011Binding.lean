module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign011Checks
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
theorem geometrySign011_physical (v : Fin 4 → ℝ) :
    value geometrySign011Source (List.ofFn v)=
      (geometrySign011Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (5515515/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign011Source,geometrySign011Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign011GradientRow : Fin 4 → List ℤ := ![geometrySign011Row1,geometrySign011Row2,geometrySign011Row3,geometrySign011Row4]
def geometrySign011GradientBound : Fin 4 → Bounds := ![geometrySign011Bound1,geometrySign011Bound2,geometrySign011Bound3,geometrySign011Bound4]
def geometrySign011GradientMass : Fin 4 → ℤ := ![geometrySign011Mass1,geometrySign011Mass2,geometrySign011Mass3,geometrySign011Mass4]
theorem geometrySign011_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign011Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign011Source geometrySign011Row0 geometrySign011GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign011Bound0 geometrySign011GradientBound geometrySign011GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign011Source_checked geometrySign011Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign011Derivative0_checked
    · exact geometrySign011Derivative1_checked
    · exact geometrySign011Derivative2_checked
    · exact geometrySign011Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign011Row1_checked.2
    · exact geometrySign011Row2_checked.2
    · exact geometrySign011Row3_checked.2
    · exact geometrySign011Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign011Sign_checked
#print axioms geometrySign011_physical
#print axioms geometrySign011_boxSign
end CatalanCore.Uniform.Root.G239.Curve
