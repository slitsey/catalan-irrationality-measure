module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign019Checks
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
theorem geometrySign019_physical (v : Fin 4 → ℝ) :
    value geometrySign019Source (List.ofFn v)=
      (geometrySign019Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).sturmD (-786429/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign019Source,geometrySign019Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign019GradientRow : Fin 4 → List ℤ := ![geometrySign019Row1,geometrySign019Row2,geometrySign019Row3,geometrySign019Row4]
def geometrySign019GradientBound : Fin 4 → Bounds := ![geometrySign019Bound1,geometrySign019Bound2,geometrySign019Bound3,geometrySign019Bound4]
def geometrySign019GradientMass : Fin 4 → ℤ := ![geometrySign019Mass1,geometrySign019Mass2,geometrySign019Mass3,geometrySign019Mass4]
theorem geometrySign019_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign019Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign019Source geometrySign019Row0 geometrySign019GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign019Bound0 geometrySign019GradientBound geometrySign019GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign019Source_checked geometrySign019Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign019Derivative0_checked
    · exact geometrySign019Derivative1_checked
    · exact geometrySign019Derivative2_checked
    · exact geometrySign019Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign019Row1_checked.2
    · exact geometrySign019Row2_checked.2
    · exact geometrySign019Row3_checked.2
    · exact geometrySign019Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign019Sign_checked
#print axioms geometrySign019_physical
#print axioms geometrySign019_boxSign
end CatalanCore.Uniform.Root.G239.Curve
