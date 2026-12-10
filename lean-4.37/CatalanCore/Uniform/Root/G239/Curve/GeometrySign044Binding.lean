module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign044Checks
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
theorem geometrySign044_physical (v : Fin 4 → ℝ) :
    value geometrySign044Source (List.ofFn v)=
      (geometrySign044Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (6291459/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign044Source,geometrySign044Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign044GradientRow : Fin 4 → List ℤ := ![geometrySign044Row1,geometrySign044Row2,geometrySign044Row3,geometrySign044Row4]
def geometrySign044GradientBound : Fin 4 → Bounds := ![geometrySign044Bound1,geometrySign044Bound2,geometrySign044Bound3,geometrySign044Bound4]
def geometrySign044GradientMass : Fin 4 → ℤ := ![geometrySign044Mass1,geometrySign044Mass2,geometrySign044Mass3,geometrySign044Mass4]
theorem geometrySign044_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign044Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign044Source geometrySign044Row0 geometrySign044GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign044Bound0 geometrySign044GradientBound geometrySign044GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign044Source_checked geometrySign044Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign044Derivative0_checked
    · exact geometrySign044Derivative1_checked
    · exact geometrySign044Derivative2_checked
    · exact geometrySign044Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign044Row1_checked.2
    · exact geometrySign044Row2_checked.2
    · exact geometrySign044Row3_checked.2
    · exact geometrySign044Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign044Sign_checked
#print axioms geometrySign044_physical
#print axioms geometrySign044_boxSign
end CatalanCore.Uniform.Root.G239.Curve
