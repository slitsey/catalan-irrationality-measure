module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign007Checks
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
theorem geometrySign007_physical (v : Fin 4 → ℝ) :
    value geometrySign007Source (List.ofFn v)=
      (geometrySign007Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (1048539/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign007Source,geometrySign007Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign007GradientRow : Fin 4 → List ℤ := ![geometrySign007Row1,geometrySign007Row2,geometrySign007Row3,geometrySign007Row4]
def geometrySign007GradientBound : Fin 4 → Bounds := ![geometrySign007Bound1,geometrySign007Bound2,geometrySign007Bound3,geometrySign007Bound4]
def geometrySign007GradientMass : Fin 4 → ℤ := ![geometrySign007Mass1,geometrySign007Mass2,geometrySign007Mass3,geometrySign007Mass4]
theorem geometrySign007_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign007Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign007Source geometrySign007Row0 geometrySign007GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign007Bound0 geometrySign007GradientBound geometrySign007GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign007Source_checked geometrySign007Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign007Derivative0_checked
    · exact geometrySign007Derivative1_checked
    · exact geometrySign007Derivative2_checked
    · exact geometrySign007Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign007Row1_checked.2
    · exact geometrySign007Row2_checked.2
    · exact geometrySign007Row3_checked.2
    · exact geometrySign007Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign007Sign_checked
#print axioms geometrySign007_physical
#print axioms geometrySign007_boxSign
end CatalanCore.Uniform.Root.G239.Curve
