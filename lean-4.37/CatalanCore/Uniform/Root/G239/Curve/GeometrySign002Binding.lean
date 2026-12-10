module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign002Checks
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
theorem geometrySign002_physical (v : Fin 4 → ℝ) :
    value geometrySign002Source (List.ofFn v)=
      (geometrySign002Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-523237/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign002Source,geometrySign002Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign002GradientRow : Fin 4 → List ℤ := ![geometrySign002Row1,geometrySign002Row2,geometrySign002Row3,geometrySign002Row4]
def geometrySign002GradientBound : Fin 4 → Bounds := ![geometrySign002Bound1,geometrySign002Bound2,geometrySign002Bound3,geometrySign002Bound4]
def geometrySign002GradientMass : Fin 4 → ℤ := ![geometrySign002Mass1,geometrySign002Mass2,geometrySign002Mass3,geometrySign002Mass4]
theorem geometrySign002_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value geometrySign002Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign002Source geometrySign002Row0 geometrySign002GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false geometrySign002Bound0 geometrySign002GradientBound geometrySign002GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign002Source_checked geometrySign002Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign002Derivative0_checked
    · exact geometrySign002Derivative1_checked
    · exact geometrySign002Derivative2_checked
    · exact geometrySign002Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign002Row1_checked.2
    · exact geometrySign002Row2_checked.2
    · exact geometrySign002Row3_checked.2
    · exact geometrySign002Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign002Sign_checked
#print axioms geometrySign002_physical
#print axioms geometrySign002_boxSign
end CatalanCore.Uniform.Root.G239.Curve
