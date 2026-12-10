module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign049Checks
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
theorem geometrySign049_physical (v : Fin 4 → ℝ) :
    value geometrySign049Source (List.ofFn v)=
      (geometrySign049Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).minusOneDiscriminant := by
  norm_num [value,monomial,geometrySign049Source,geometrySign049Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign049GradientRow : Fin 4 → List ℤ := ![geometrySign049Row1,geometrySign049Row2,geometrySign049Row3,geometrySign049Row4]
def geometrySign049GradientBound : Fin 4 → Bounds := ![geometrySign049Bound1,geometrySign049Bound2,geometrySign049Bound3,geometrySign049Bound4]
def geometrySign049GradientMass : Fin 4 → ℤ := ![geometrySign049Mass1,geometrySign049Mass2,geometrySign049Mass3,geometrySign049Mass4]
theorem geometrySign049_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign049Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign049Source geometrySign049Row0 geometrySign049GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign049Bound0 geometrySign049GradientBound geometrySign049GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign049Source_checked geometrySign049Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign049Derivative0_checked
    · exact geometrySign049Derivative1_checked
    · exact geometrySign049Derivative2_checked
    · exact geometrySign049Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign049Row1_checked.2
    · exact geometrySign049Row2_checked.2
    · exact geometrySign049Row3_checked.2
    · exact geometrySign049Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign049Sign_checked
#print axioms geometrySign049_physical
#print axioms geometrySign049_boxSign
end CatalanCore.Uniform.Root.G239.Curve
