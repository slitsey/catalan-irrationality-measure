module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign028Checks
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
theorem geometrySign028_physical (v : Fin 4 → ℝ) :
    value geometrySign028Source (List.ofFn v)=
      (geometrySign028Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (524291/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign028Source,geometrySign028Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign028GradientRow : Fin 4 → List ℤ := ![geometrySign028Row1,geometrySign028Row2,geometrySign028Row3,geometrySign028Row4]
def geometrySign028GradientBound : Fin 4 → Bounds := ![geometrySign028Bound1,geometrySign028Bound2,geometrySign028Bound3,geometrySign028Bound4]
def geometrySign028GradientMass : Fin 4 → ℤ := ![geometrySign028Mass1,geometrySign028Mass2,geometrySign028Mass3,geometrySign028Mass4]
theorem geometrySign028_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign028Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign028Source geometrySign028Row0 geometrySign028GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign028Bound0 geometrySign028GradientBound geometrySign028GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign028Source_checked geometrySign028Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign028Derivative0_checked
    · exact geometrySign028Derivative1_checked
    · exact geometrySign028Derivative2_checked
    · exact geometrySign028Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign028Row1_checked.2
    · exact geometrySign028Row2_checked.2
    · exact geometrySign028Row3_checked.2
    · exact geometrySign028Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign028Sign_checked
#print axioms geometrySign028_physical
#print axioms geometrySign028_boxSign
end CatalanCore.Uniform.Root.G239.Curve
