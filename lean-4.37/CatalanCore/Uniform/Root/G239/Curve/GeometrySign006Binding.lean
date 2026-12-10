module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign006Checks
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
theorem geometrySign006_physical (v : Fin 4 → ℝ) :
    value geometrySign006Source (List.ofFn v)=
      (geometrySign006Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (1048515/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign006Source,geometrySign006Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign006GradientRow : Fin 4 → List ℤ := ![geometrySign006Row1,geometrySign006Row2,geometrySign006Row3,geometrySign006Row4]
def geometrySign006GradientBound : Fin 4 → Bounds := ![geometrySign006Bound1,geometrySign006Bound2,geometrySign006Bound3,geometrySign006Bound4]
def geometrySign006GradientMass : Fin 4 → ℤ := ![geometrySign006Mass1,geometrySign006Mass2,geometrySign006Mass3,geometrySign006Mass4]
theorem geometrySign006_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign006Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign006Source geometrySign006Row0 geometrySign006GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign006Bound0 geometrySign006GradientBound geometrySign006GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign006Source_checked geometrySign006Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign006Derivative0_checked
    · exact geometrySign006Derivative1_checked
    · exact geometrySign006Derivative2_checked
    · exact geometrySign006Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign006Row1_checked.2
    · exact geometrySign006Row2_checked.2
    · exact geometrySign006Row3_checked.2
    · exact geometrySign006Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign006Sign_checked
#print axioms geometrySign006_physical
#print axioms geometrySign006_boxSign
end CatalanCore.Uniform.Root.G239.Curve
