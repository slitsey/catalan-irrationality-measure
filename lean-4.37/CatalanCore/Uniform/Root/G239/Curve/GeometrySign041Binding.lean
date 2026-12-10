module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign041Checks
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
theorem geometrySign041_physical (v : Fin 4 → ℝ) :
    value geometrySign041Source (List.ofFn v)=
      (geometrySign041Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (2621443/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign041Source,geometrySign041Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign041GradientRow : Fin 4 → List ℤ := ![geometrySign041Row1,geometrySign041Row2,geometrySign041Row3,geometrySign041Row4]
def geometrySign041GradientBound : Fin 4 → Bounds := ![geometrySign041Bound1,geometrySign041Bound2,geometrySign041Bound3,geometrySign041Bound4]
def geometrySign041GradientMass : Fin 4 → ℤ := ![geometrySign041Mass1,geometrySign041Mass2,geometrySign041Mass3,geometrySign041Mass4]
theorem geometrySign041_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign041Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign041Source geometrySign041Row0 geometrySign041GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign041Bound0 geometrySign041GradientBound geometrySign041GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign041Source_checked geometrySign041Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign041Derivative0_checked
    · exact geometrySign041Derivative1_checked
    · exact geometrySign041Derivative2_checked
    · exact geometrySign041Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign041Row1_checked.2
    · exact geometrySign041Row2_checked.2
    · exact geometrySign041Row3_checked.2
    · exact geometrySign041Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign041Sign_checked
#print axioms geometrySign041_physical
#print axioms geometrySign041_boxSign
end CatalanCore.Uniform.Root.G239.Curve
