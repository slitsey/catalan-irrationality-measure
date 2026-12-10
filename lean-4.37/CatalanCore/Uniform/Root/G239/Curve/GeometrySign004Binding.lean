module
public import CatalanCore.Uniform.Root.G239.Curve.GeometrySign004Checks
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
theorem geometrySign004_physical (v : Fin 4 → ℝ) :
    value geometrySign004Source (List.ofFn v)=
      (geometrySign004Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (6499/1048577 : ℝ) := by
  norm_num [value,monomial,geometrySign004Source,geometrySign004Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def geometrySign004GradientRow : Fin 4 → List ℤ := ![geometrySign004Row1,geometrySign004Row2,geometrySign004Row3,geometrySign004Row4]
def geometrySign004GradientBound : Fin 4 → Bounds := ![geometrySign004Bound1,geometrySign004Bound2,geometrySign004Bound3,geometrySign004Bound4]
def geometrySign004GradientMass : Fin 4 → ℤ := ![geometrySign004Mass1,geometrySign004Mass2,geometrySign004Mass3,geometrySign004Mass4]
theorem geometrySign004_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value geometrySign004Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign geometrySign004Source geometrySign004Row0 geometrySign004GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true geometrySign004Bound0 geometrySign004GradientBound geometrySign004GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass geometrySign004Source_checked geometrySign004Row0_checked.2.1
  · intro j
    fin_cases j
    · exact geometrySign004Derivative0_checked
    · exact geometrySign004Derivative1_checked
    · exact geometrySign004Derivative2_checked
    · exact geometrySign004Derivative3_checked
  · intro j
    fin_cases j
    · exact geometrySign004Row1_checked.2
    · exact geometrySign004Row2_checked.2
    · exact geometrySign004Row3_checked.2
    · exact geometrySign004Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact geometrySign004Sign_checked
#print axioms geometrySign004_physical
#print axioms geometrySign004_boxSign
end CatalanCore.Uniform.Root.G239.Curve
