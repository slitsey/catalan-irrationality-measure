module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign008Checks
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
theorem geometrySign008_physical (v : Fin 4 → ℝ) :
    value geometrySign008Source (List.ofFn v)=
      (geometrySign008Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (61683/61681 : ℝ) := by
  norm_num [value,monomial,geometrySign008Source,geometrySign008Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign008GradientRow : Fin 4 → List ℤ := ![geometrySign008Row1,geometrySign008Row2,geometrySign008Row3,geometrySign008Row4]
def geometrySign008GradientBound : Fin 4 → Bounds := ![geometrySign008Bound1,geometrySign008Bound2,geometrySign008Bound3,geometrySign008Bound4]
def geometrySign008GradientMass : Fin 4 → ℤ := ![geometrySign008Mass1,geometrySign008Mass2,geometrySign008Mass3,geometrySign008Mass4]
theorem geometrySign008_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign008Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign008Source geometrySign008Row0 geometrySign008GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign008Bound0 geometrySign008GradientBound geometrySign008GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign008Source_checked geometrySign008Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign008Derivative0_checked
    · exact geometrySign008Derivative1_checked
    · exact geometrySign008Derivative2_checked
    · exact geometrySign008Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign008Row1_checked.2
    · exact geometrySign008Row2_checked.2
    · exact geometrySign008Row3_checked.2
    · exact geometrySign008Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign008Sign_checked
#print axioms geometrySign008_physical
#print axioms geometrySign008_boxSign
end CatalanCore.Uniform.Root.G239.Curve
