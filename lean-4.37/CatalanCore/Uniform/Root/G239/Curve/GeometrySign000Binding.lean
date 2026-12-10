module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign000Checks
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
theorem geometrySign000_physical (v : Fin 4 → ℝ) :
    value geometrySign000Source (List.ofFn v)=
      (geometrySign000Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-5360325/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign000Source,geometrySign000Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign000GradientRow : Fin 4 → List ℤ := ![geometrySign000Row1,geometrySign000Row2,geometrySign000Row3,geometrySign000Row4]
def geometrySign000GradientBound : Fin 4 → Bounds := ![geometrySign000Bound1,geometrySign000Bound2,geometrySign000Bound3,geometrySign000Bound4]
def geometrySign000GradientMass : Fin 4 → ℤ := ![geometrySign000Mass1,geometrySign000Mass2,geometrySign000Mass3,geometrySign000Mass4]
theorem geometrySign000_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign000Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign000Source geometrySign000Row0 geometrySign000GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign000Bound0 geometrySign000GradientBound geometrySign000GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign000Source_checked geometrySign000Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign000Derivative0_checked
    · exact geometrySign000Derivative1_checked
    · exact geometrySign000Derivative2_checked
    · exact geometrySign000Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign000Row1_checked.2
    · exact geometrySign000Row2_checked.2
    · exact geometrySign000Row3_checked.2
    · exact geometrySign000Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign000Sign_checked
#print axioms geometrySign000_physical
#print axioms geometrySign000_boxSign
end CatalanCore.Uniform.Root.G239.Curve
