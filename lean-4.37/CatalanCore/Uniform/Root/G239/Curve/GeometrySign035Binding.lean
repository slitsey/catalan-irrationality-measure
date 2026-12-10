module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign035Checks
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
theorem geometrySign035_physical (v : Fin 4 → ℝ) :
    value geometrySign035Source (List.ofFn v)=
      (geometrySign035Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (1048555/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign035Source,geometrySign035Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign035GradientRow : Fin 4 → List ℤ := ![geometrySign035Row1,geometrySign035Row2,geometrySign035Row3,geometrySign035Row4]
def geometrySign035GradientBound : Fin 4 → Bounds := ![geometrySign035Bound1,geometrySign035Bound2,geometrySign035Bound3,geometrySign035Bound4]
def geometrySign035GradientMass : Fin 4 → ℤ := ![geometrySign035Mass1,geometrySign035Mass2,geometrySign035Mass3,geometrySign035Mass4]
theorem geometrySign035_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign035Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign035Source geometrySign035Row0 geometrySign035GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign035Bound0 geometrySign035GradientBound geometrySign035GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign035Source_checked geometrySign035Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign035Derivative0_checked
    · exact geometrySign035Derivative1_checked
    · exact geometrySign035Derivative2_checked
    · exact geometrySign035Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign035Row1_checked.2
    · exact geometrySign035Row2_checked.2
    · exact geometrySign035Row3_checked.2
    · exact geometrySign035Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign035Sign_checked
#print axioms geometrySign035_physical
#print axioms geometrySign035_boxSign
end CatalanCore.Uniform.Root.G239.Curve
