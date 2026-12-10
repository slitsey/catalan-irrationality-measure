module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign012Checks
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
theorem geometrySign012_physical (v : Fin 4 → ℝ) :
    value geometrySign012Source (List.ofFn v)=
      (geometrySign012Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (-6291461/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign012Source,geometrySign012Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign012GradientRow : Fin 4 → List ℤ := ![geometrySign012Row1,geometrySign012Row2,geometrySign012Row3,geometrySign012Row4]
def geometrySign012GradientBound : Fin 4 → Bounds := ![geometrySign012Bound1,geometrySign012Bound2,geometrySign012Bound3,geometrySign012Bound4]
def geometrySign012GradientMass : Fin 4 → ℤ := ![geometrySign012Mass1,geometrySign012Mass2,geometrySign012Mass3,geometrySign012Mass4]
theorem geometrySign012_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign012Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign012Source geometrySign012Row0 geometrySign012GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign012Bound0 geometrySign012GradientBound geometrySign012GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign012Source_checked geometrySign012Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign012Derivative0_checked
    · exact geometrySign012Derivative1_checked
    · exact geometrySign012Derivative2_checked
    · exact geometrySign012Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign012Row1_checked.2
    · exact geometrySign012Row2_checked.2
    · exact geometrySign012Row3_checked.2
    · exact geometrySign012Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign012Sign_checked
#print axioms geometrySign012_physical
#print axioms geometrySign012_boxSign
end CatalanCore.Uniform.Root.G239.Curve
