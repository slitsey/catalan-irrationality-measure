module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign029Checks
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
theorem geometrySign029_physical (v : Fin 4 → ℝ) :
    value geometrySign029Source (List.ofFn v)=
      (geometrySign029Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (524291/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign029Source,geometrySign029Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign029GradientRow : Fin 4 → List ℤ := ![geometrySign029Row1,geometrySign029Row2,geometrySign029Row3,geometrySign029Row4]
def geometrySign029GradientBound : Fin 4 → Bounds := ![geometrySign029Bound1,geometrySign029Bound2,geometrySign029Bound3,geometrySign029Bound4]
def geometrySign029GradientMass : Fin 4 → ℤ := ![geometrySign029Mass1,geometrySign029Mass2,geometrySign029Mass3,geometrySign029Mass4]
theorem geometrySign029_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign029Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign029Source geometrySign029Row0 geometrySign029GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign029Bound0 geometrySign029GradientBound geometrySign029GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign029Source_checked geometrySign029Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign029Derivative0_checked
    · exact geometrySign029Derivative1_checked
    · exact geometrySign029Derivative2_checked
    · exact geometrySign029Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign029Row1_checked.2
    · exact geometrySign029Row2_checked.2
    · exact geometrySign029Row3_checked.2
    · exact geometrySign029Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign029Sign_checked
#print axioms geometrySign029_physical
#print axioms geometrySign029_boxSign
end CatalanCore.Uniform.Root.G239.Curve
