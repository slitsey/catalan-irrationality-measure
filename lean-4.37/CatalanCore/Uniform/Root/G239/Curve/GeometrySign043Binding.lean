module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign043Checks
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
theorem geometrySign043_physical (v : Fin 4 → ℝ) :
    value geometrySign043Source (List.ofFn v)=
      (geometrySign043Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (6291459/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign043Source,geometrySign043Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign043GradientRow : Fin 4 → List ℤ := ![geometrySign043Row1,geometrySign043Row2,geometrySign043Row3,geometrySign043Row4]
def geometrySign043GradientBound : Fin 4 → Bounds := ![geometrySign043Bound1,geometrySign043Bound2,geometrySign043Bound3,geometrySign043Bound4]
def geometrySign043GradientMass : Fin 4 → ℤ := ![geometrySign043Mass1,geometrySign043Mass2,geometrySign043Mass3,geometrySign043Mass4]
theorem geometrySign043_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign043Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign043Source geometrySign043Row0 geometrySign043GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign043Bound0 geometrySign043GradientBound geometrySign043GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign043Source_checked geometrySign043Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign043Derivative0_checked
    · exact geometrySign043Derivative1_checked
    · exact geometrySign043Derivative2_checked
    · exact geometrySign043Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign043Row1_checked.2
    · exact geometrySign043Row2_checked.2
    · exact geometrySign043Row3_checked.2
    · exact geometrySign043Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign043Sign_checked
#print axioms geometrySign043_physical
#print axioms geometrySign043_boxSign
end CatalanCore.Uniform.Root.G239.Curve
