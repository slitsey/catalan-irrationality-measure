module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign021Checks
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
theorem geometrySign021_physical (v : Fin 4 → ℝ) :
    value geometrySign021Source (List.ofFn v)=
      (geometrySign021Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (-262141/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign021Source,geometrySign021Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign021GradientRow : Fin 4 → List ℤ := ![geometrySign021Row1,geometrySign021Row2,geometrySign021Row3,geometrySign021Row4]
def geometrySign021GradientBound : Fin 4 → Bounds := ![geometrySign021Bound1,geometrySign021Bound2,geometrySign021Bound3,geometrySign021Bound4]
def geometrySign021GradientMass : Fin 4 → ℤ := ![geometrySign021Mass1,geometrySign021Mass2,geometrySign021Mass3,geometrySign021Mass4]
theorem geometrySign021_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign021Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign021Source geometrySign021Row0 geometrySign021GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign021Bound0 geometrySign021GradientBound geometrySign021GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign021Source_checked geometrySign021Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign021Derivative0_checked
    · exact geometrySign021Derivative1_checked
    · exact geometrySign021Derivative2_checked
    · exact geometrySign021Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign021Row1_checked.2
    · exact geometrySign021Row2_checked.2
    · exact geometrySign021Row3_checked.2
    · exact geometrySign021Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign021Sign_checked
#print axioms geometrySign021_physical
#print axioms geometrySign021_boxSign
end CatalanCore.Uniform.Root.G239.Curve
