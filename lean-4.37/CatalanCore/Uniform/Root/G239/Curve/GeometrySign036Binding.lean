module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign036Checks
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
theorem geometrySign036_physical (v : Fin 4 → ℝ) :
    value geometrySign036Source (List.ofFn v)=
      (geometrySign036Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (1048587/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign036Source,geometrySign036Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign036GradientRow : Fin 4 → List ℤ := ![geometrySign036Row1,geometrySign036Row2,geometrySign036Row3,geometrySign036Row4]
def geometrySign036GradientBound : Fin 4 → Bounds := ![geometrySign036Bound1,geometrySign036Bound2,geometrySign036Bound3,geometrySign036Bound4]
def geometrySign036GradientMass : Fin 4 → ℤ := ![geometrySign036Mass1,geometrySign036Mass2,geometrySign036Mass3,geometrySign036Mass4]
theorem geometrySign036_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign036Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign036Source geometrySign036Row0 geometrySign036GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign036Bound0 geometrySign036GradientBound geometrySign036GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign036Source_checked geometrySign036Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign036Derivative0_checked
    · exact geometrySign036Derivative1_checked
    · exact geometrySign036Derivative2_checked
    · exact geometrySign036Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign036Row1_checked.2
    · exact geometrySign036Row2_checked.2
    · exact geometrySign036Row3_checked.2
    · exact geometrySign036Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign036Sign_checked
#print axioms geometrySign036_physical
#print axioms geometrySign036_boxSign
end CatalanCore.Uniform.Root.G239.Curve
