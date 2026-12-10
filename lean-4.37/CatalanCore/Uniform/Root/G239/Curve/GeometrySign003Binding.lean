module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign003Checks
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
theorem geometrySign003_physical (v : Fin 4 → ℝ) :
    value geometrySign003Source (List.ofFn v)=
      (geometrySign003Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-30717/61681 : ℝ) := by
  norm_num [value,monomial,geometrySign003Source,geometrySign003Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign003GradientRow : Fin 4 → List ℤ := ![geometrySign003Row1,geometrySign003Row2,geometrySign003Row3,geometrySign003Row4]
def geometrySign003GradientBound : Fin 4 → Bounds := ![geometrySign003Bound1,geometrySign003Bound2,geometrySign003Bound3,geometrySign003Bound4]
def geometrySign003GradientMass : Fin 4 → ℤ := ![geometrySign003Mass1,geometrySign003Mass2,geometrySign003Mass3,geometrySign003Mass4]
theorem geometrySign003_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign003Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign003Source geometrySign003Row0 geometrySign003GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign003Bound0 geometrySign003GradientBound geometrySign003GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign003Source_checked geometrySign003Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign003Derivative0_checked
    · exact geometrySign003Derivative1_checked
    · exact geometrySign003Derivative2_checked
    · exact geometrySign003Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign003Row1_checked.2
    · exact geometrySign003Row2_checked.2
    · exact geometrySign003Row3_checked.2
    · exact geometrySign003Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign003Sign_checked
#print axioms geometrySign003_physical
#print axioms geometrySign003_boxSign
end CatalanCore.Uniform.Root.G239.Curve
