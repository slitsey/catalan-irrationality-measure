module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign017Checks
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
theorem geometrySign017_physical (v : Fin 4 → ℝ) :
    value geometrySign017Source (List.ofFn v)=
      (geometrySign017Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (-2097157/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign017Source,geometrySign017Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign017GradientRow : Fin 4 → List ℤ := ![geometrySign017Row1,geometrySign017Row2,geometrySign017Row3,geometrySign017Row4]
def geometrySign017GradientBound : Fin 4 → Bounds := ![geometrySign017Bound1,geometrySign017Bound2,geometrySign017Bound3,geometrySign017Bound4]
def geometrySign017GradientMass : Fin 4 → ℤ := ![geometrySign017Mass1,geometrySign017Mass2,geometrySign017Mass3,geometrySign017Mass4]
theorem geometrySign017_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign017Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign017Source geometrySign017Row0 geometrySign017GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign017Bound0 geometrySign017GradientBound geometrySign017GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign017Source_checked geometrySign017Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign017Derivative0_checked
    · exact geometrySign017Derivative1_checked
    · exact geometrySign017Derivative2_checked
    · exact geometrySign017Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign017Row1_checked.2
    · exact geometrySign017Row2_checked.2
    · exact geometrySign017Row3_checked.2
    · exact geometrySign017Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign017Sign_checked
#print axioms geometrySign017_physical
#print axioms geometrySign017_boxSign
end CatalanCore.Uniform.Root.G239.Curve
