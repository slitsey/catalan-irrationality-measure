module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign038Checks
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
theorem geometrySign038_physical (v : Fin 4 → ℝ) :
    value geometrySign038Source (List.ofFn v)=
      (geometrySign038Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (1048587/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign038Source,geometrySign038Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign038GradientRow : Fin 4 → List ℤ := ![geometrySign038Row1,geometrySign038Row2,geometrySign038Row3,geometrySign038Row4]
def geometrySign038GradientBound : Fin 4 → Bounds := ![geometrySign038Bound1,geometrySign038Bound2,geometrySign038Bound3,geometrySign038Bound4]
def geometrySign038GradientMass : Fin 4 → ℤ := ![geometrySign038Mass1,geometrySign038Mass2,geometrySign038Mass3,geometrySign038Mass4]
theorem geometrySign038_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign038Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign038Source geometrySign038Row0 geometrySign038GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign038Bound0 geometrySign038GradientBound geometrySign038GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign038Source_checked geometrySign038Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign038Derivative0_checked
    · exact geometrySign038Derivative1_checked
    · exact geometrySign038Derivative2_checked
    · exact geometrySign038Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign038Row1_checked.2
    · exact geometrySign038Row2_checked.2
    · exact geometrySign038Row3_checked.2
    · exact geometrySign038Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign038Sign_checked
#print axioms geometrySign038_physical
#print axioms geometrySign038_boxSign
end CatalanCore.Uniform.Root.G239.Curve
