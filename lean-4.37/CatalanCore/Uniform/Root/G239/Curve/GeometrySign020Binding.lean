module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign020Checks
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
theorem geometrySign020_physical (v : Fin 4 → ℝ) :
    value geometrySign020Source (List.ofFn v)=
      (geometrySign020Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (-786429/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign020Source,geometrySign020Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign020GradientRow : Fin 4 → List ℤ := ![geometrySign020Row1,geometrySign020Row2,geometrySign020Row3,geometrySign020Row4]
def geometrySign020GradientBound : Fin 4 → Bounds := ![geometrySign020Bound1,geometrySign020Bound2,geometrySign020Bound3,geometrySign020Bound4]
def geometrySign020GradientMass : Fin 4 → ℤ := ![geometrySign020Mass1,geometrySign020Mass2,geometrySign020Mass3,geometrySign020Mass4]
theorem geometrySign020_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign020Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign020Source geometrySign020Row0 geometrySign020GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign020Bound0 geometrySign020GradientBound geometrySign020GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign020Source_checked geometrySign020Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign020Derivative0_checked
    · exact geometrySign020Derivative1_checked
    · exact geometrySign020Derivative2_checked
    · exact geometrySign020Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign020Row1_checked.2
    · exact geometrySign020Row2_checked.2
    · exact geometrySign020Row3_checked.2
    · exact geometrySign020Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign020Sign_checked
#print axioms geometrySign020_physical
#print axioms geometrySign020_boxSign
end CatalanCore.Uniform.Root.G239.Curve
