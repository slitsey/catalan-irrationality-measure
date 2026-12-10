module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign018Checks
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
theorem geometrySign018_physical (v : Fin 4 → ℝ) :
    value geometrySign018Source (List.ofFn v)=
      (geometrySign018Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmA (-786429/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign018Source,geometrySign018Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign018GradientRow : Fin 4 → List ℤ := ![geometrySign018Row1,geometrySign018Row2,geometrySign018Row3,geometrySign018Row4]
def geometrySign018GradientBound : Fin 4 → Bounds := ![geometrySign018Bound1,geometrySign018Bound2,geometrySign018Bound3,geometrySign018Bound4]
def geometrySign018GradientMass : Fin 4 → ℤ := ![geometrySign018Mass1,geometrySign018Mass2,geometrySign018Mass3,geometrySign018Mass4]
theorem geometrySign018_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign018Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign018Source geometrySign018Row0 geometrySign018GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign018Bound0 geometrySign018GradientBound geometrySign018GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign018Source_checked geometrySign018Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign018Derivative0_checked
    · exact geometrySign018Derivative1_checked
    · exact geometrySign018Derivative2_checked
    · exact geometrySign018Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign018Row1_checked.2
    · exact geometrySign018Row2_checked.2
    · exact geometrySign018Row3_checked.2
    · exact geometrySign018Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign018Sign_checked
#print axioms geometrySign018_physical
#print axioms geometrySign018_boxSign
end CatalanCore.Uniform.Root.G239.Curve
