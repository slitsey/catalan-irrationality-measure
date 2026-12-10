module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign022Checks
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
theorem geometrySign022_physical (v : Fin 4 → ℝ) :
    value geometrySign022Source (List.ofFn v)=
      (geometrySign022Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (-262141/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign022Source,geometrySign022Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign022GradientRow : Fin 4 → List ℤ := ![geometrySign022Row1,geometrySign022Row2,geometrySign022Row3,geometrySign022Row4]
def geometrySign022GradientBound : Fin 4 → Bounds := ![geometrySign022Bound1,geometrySign022Bound2,geometrySign022Bound3,geometrySign022Bound4]
def geometrySign022GradientMass : Fin 4 → ℤ := ![geometrySign022Mass1,geometrySign022Mass2,geometrySign022Mass3,geometrySign022Mass4]
theorem geometrySign022_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign022Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign022Source geometrySign022Row0 geometrySign022GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign022Bound0 geometrySign022GradientBound geometrySign022GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign022Source_checked geometrySign022Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign022Derivative0_checked
    · exact geometrySign022Derivative1_checked
    · exact geometrySign022Derivative2_checked
    · exact geometrySign022Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign022Row1_checked.2
    · exact geometrySign022Row2_checked.2
    · exact geometrySign022Row3_checked.2
    · exact geometrySign022Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign022Sign_checked
#print axioms geometrySign022_physical
#print axioms geometrySign022_boxSign
end CatalanCore.Uniform.Root.G239.Curve
