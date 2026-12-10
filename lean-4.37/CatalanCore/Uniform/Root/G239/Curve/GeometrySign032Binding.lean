module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign032Checks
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
theorem geometrySign032_physical (v : Fin 4 → ℝ) :
    value geometrySign032Source (List.ofFn v)=
      (geometrySign032Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (943723/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign032Source,geometrySign032Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign032GradientRow : Fin 4 → List ℤ := ![geometrySign032Row1,geometrySign032Row2,geometrySign032Row3,geometrySign032Row4]
def geometrySign032GradientBound : Fin 4 → Bounds := ![geometrySign032Bound1,geometrySign032Bound2,geometrySign032Bound3,geometrySign032Bound4]
def geometrySign032GradientMass : Fin 4 → ℤ := ![geometrySign032Mass1,geometrySign032Mass2,geometrySign032Mass3,geometrySign032Mass4]
theorem geometrySign032_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign032Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign032Source geometrySign032Row0 geometrySign032GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign032Bound0 geometrySign032GradientBound geometrySign032GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign032Source_checked geometrySign032Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign032Derivative0_checked
    · exact geometrySign032Derivative1_checked
    · exact geometrySign032Derivative2_checked
    · exact geometrySign032Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign032Row1_checked.2
    · exact geometrySign032Row2_checked.2
    · exact geometrySign032Row3_checked.2
    · exact geometrySign032Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign032Sign_checked
#print axioms geometrySign032_physical
#print axioms geometrySign032_boxSign
end CatalanCore.Uniform.Root.G239.Curve
