module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign023Checks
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
theorem geometrySign023_physical (v : Fin 4 → ℝ) :
    value geometrySign023Source (List.ofFn v)=
      (geometrySign023Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).monicDiscriminant (-262141/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign023Source,geometrySign023Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign023GradientRow : Fin 4 → List ℤ := ![geometrySign023Row1,geometrySign023Row2,geometrySign023Row3,geometrySign023Row4]
def geometrySign023GradientBound : Fin 4 → Bounds := ![geometrySign023Bound1,geometrySign023Bound2,geometrySign023Bound3,geometrySign023Bound4]
def geometrySign023GradientMass : Fin 4 → ℤ := ![geometrySign023Mass1,geometrySign023Mass2,geometrySign023Mass3,geometrySign023Mass4]
theorem geometrySign023_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign023Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign023Source geometrySign023Row0 geometrySign023GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign023Bound0 geometrySign023GradientBound geometrySign023GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign023Source_checked geometrySign023Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign023Derivative0_checked
    · exact geometrySign023Derivative1_checked
    · exact geometrySign023Derivative2_checked
    · exact geometrySign023Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign023Row1_checked.2
    · exact geometrySign023Row2_checked.2
    · exact geometrySign023Row3_checked.2
    · exact geometrySign023Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign023Sign_checked
#print axioms geometrySign023_physical
#print axioms geometrySign023_boxSign
end CatalanCore.Uniform.Root.G239.Curve
