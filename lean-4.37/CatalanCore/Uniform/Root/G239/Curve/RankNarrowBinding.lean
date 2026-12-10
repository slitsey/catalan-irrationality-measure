module
public import CatalanCore.Uniform.Root.G239.Curve.RankNarrowChecks
public import CatalanCore.Uniform.Root.G239.Curve.GeometryValues
public import CatalanCore.Uniform.Root.G239.Curve.GeometryUnitSound
public import CatalanCore.Uniform.Root.G239.Curve.DenseGradientSign
@[expose] public section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option Elab.async false
set_option profiler true
set_option profiler.threshold 1
namespace CatalanCore.Uniform.Root.G239.Curve
open ListPolynomial IntegerSystem AlgebraicData
theorem rankNarrow000_physical (v : Fin 4 → ℝ) :
    value rankNarrow000Source (List.ofFn v)=
      (rankNarrow000Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-5620560316725/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow000Source,rankNarrow000Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow000GradientRow : Fin 4 → List ℤ := ![rankNarrow000Row1,rankNarrow000Row2,rankNarrow000Row3,rankNarrow000Row4]
def rankNarrow000GradientBound : Fin 4 → Bounds := ![rankNarrow000Bound1,rankNarrow000Bound2,rankNarrow000Bound3,rankNarrow000Bound4]
def rankNarrow000GradientMass : Fin 4 → ℤ := ![rankNarrow000Mass1,rankNarrow000Mass2,rankNarrow000Mass3,rankNarrow000Mass4]
theorem rankNarrow000_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value rankNarrow000Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow000Source rankNarrow000Row0 rankNarrow000GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true rankNarrow000Bound0 rankNarrow000GradientBound rankNarrow000GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow000Source_checked rankNarrow000Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow000Derivative0_checked
    · exact rankNarrow000Derivative1_checked
    · exact rankNarrow000Derivative2_checked
    · exact rankNarrow000Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow000Row1_checked.2
    · exact rankNarrow000Row2_checked.2
    · exact rankNarrow000Row3_checked.2
    · exact rankNarrow000Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow000Sign_checked
#print axioms rankNarrow000_physical
#print axioms rankNarrow000_boxSign

theorem rankNarrow001_physical (v : Fin 4 → ℝ) :
    value rankNarrow001Source (List.ofFn v)=
      (rankNarrow001Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-5620558117701/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow001Source,rankNarrow001Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow001GradientRow : Fin 4 → List ℤ := ![rankNarrow001Row1,rankNarrow001Row2,rankNarrow001Row3,rankNarrow001Row4]
def rankNarrow001GradientBound : Fin 4 → Bounds := ![rankNarrow001Bound1,rankNarrow001Bound2,rankNarrow001Bound3,rankNarrow001Bound4]
def rankNarrow001GradientMass : Fin 4 → ℤ := ![rankNarrow001Mass1,rankNarrow001Mass2,rankNarrow001Mass3,rankNarrow001Mass4]
theorem rankNarrow001_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value rankNarrow001Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow001Source rankNarrow001Row0 rankNarrow001GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false rankNarrow001Bound0 rankNarrow001GradientBound rankNarrow001GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow001Source_checked rankNarrow001Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow001Derivative0_checked
    · exact rankNarrow001Derivative1_checked
    · exact rankNarrow001Derivative2_checked
    · exact rankNarrow001Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow001Row1_checked.2
    · exact rankNarrow001Row2_checked.2
    · exact rankNarrow001Row3_checked.2
    · exact rankNarrow001Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow001Sign_checked
#print axioms rankNarrow001_physical
#print axioms rankNarrow001_boxSign

theorem rankNarrow002_physical (v : Fin 4 → ℝ) :
    value rankNarrow002Source (List.ofFn v)=
      (rankNarrow002Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-548339789533/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow002Source,rankNarrow002Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow002GradientRow : Fin 4 → List ℤ := ![rankNarrow002Row1,rankNarrow002Row2,rankNarrow002Row3,rankNarrow002Row4]
def rankNarrow002GradientBound : Fin 4 → Bounds := ![rankNarrow002Bound1,rankNarrow002Bound2,rankNarrow002Bound3,rankNarrow002Bound4]
def rankNarrow002GradientMass : Fin 4 → ℤ := ![rankNarrow002Mass1,rankNarrow002Mass2,rankNarrow002Mass3,rankNarrow002Mass4]
theorem rankNarrow002_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value rankNarrow002Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow002Source rankNarrow002Row0 rankNarrow002GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false rankNarrow002Bound0 rankNarrow002GradientBound rankNarrow002GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow002Source_checked rankNarrow002Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow002Derivative0_checked
    · exact rankNarrow002Derivative1_checked
    · exact rankNarrow002Derivative2_checked
    · exact rankNarrow002Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow002Row1_checked.2
    · exact rankNarrow002Row2_checked.2
    · exact rankNarrow002Row3_checked.2
    · exact rankNarrow002Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow002Sign_checked
#print axioms rankNarrow002_physical
#print axioms rankNarrow002_boxSign

theorem rankNarrow003_physical (v : Fin 4 → ℝ) :
    value rankNarrow003Source (List.ofFn v)=
      (rankNarrow003Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (-548337590509/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow003Source,rankNarrow003Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow003GradientRow : Fin 4 → List ℤ := ![rankNarrow003Row1,rankNarrow003Row2,rankNarrow003Row3,rankNarrow003Row4]
def rankNarrow003GradientBound : Fin 4 → Bounds := ![rankNarrow003Bound1,rankNarrow003Bound2,rankNarrow003Bound3,rankNarrow003Bound4]
def rankNarrow003GradientMass : Fin 4 → ℤ := ![rankNarrow003Mass1,rankNarrow003Mass2,rankNarrow003Mass3,rankNarrow003Mass4]
theorem rankNarrow003_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value rankNarrow003Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow003Source rankNarrow003Row0 rankNarrow003GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true rankNarrow003Bound0 rankNarrow003GradientBound rankNarrow003GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow003Source_checked rankNarrow003Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow003Derivative0_checked
    · exact rankNarrow003Derivative1_checked
    · exact rankNarrow003Derivative2_checked
    · exact rankNarrow003Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow003Row1_checked.2
    · exact rankNarrow003Row2_checked.2
    · exact rankNarrow003Row3_checked.2
    · exact rankNarrow003Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow003Sign_checked
#print axioms rankNarrow003_physical
#print axioms rankNarrow003_boxSign

theorem rankNarrow004_physical (v : Fin 4 → ℝ) :
    value rankNarrow004Source (List.ofFn v)=
      (rankNarrow004Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (5782392762971/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow004Source,rankNarrow004Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow004GradientRow : Fin 4 → List ℤ := ![rankNarrow004Row1,rankNarrow004Row2,rankNarrow004Row3,rankNarrow004Row4]
def rankNarrow004GradientBound : Fin 4 → Bounds := ![rankNarrow004Bound1,rankNarrow004Bound2,rankNarrow004Bound3,rankNarrow004Bound4]
def rankNarrow004GradientMass : Fin 4 → ℤ := ![rankNarrow004Mass1,rankNarrow004Mass2,rankNarrow004Mass3,rankNarrow004Mass4]
theorem rankNarrow004_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    value rankNarrow004Source (List.ofFn x)<0 := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow004Source rankNarrow004Row0 rankNarrow004GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    false rankNarrow004Bound0 rankNarrow004GradientBound rankNarrow004GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow004Source_checked rankNarrow004Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow004Derivative0_checked
    · exact rankNarrow004Derivative1_checked
    · exact rankNarrow004Derivative2_checked
    · exact rankNarrow004Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow004Row1_checked.2
    · exact rankNarrow004Row2_checked.2
    · exact rankNarrow004Row3_checked.2
    · exact rankNarrow004Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow004Sign_checked
#print axioms rankNarrow004_physical
#print axioms rankNarrow004_boxSign

theorem rankNarrow005_physical (v : Fin 4 → ℝ) :
    value rankNarrow005Source (List.ofFn v)=
      (rankNarrow005Denominator : ℝ)*(coefficientData CatalanCore.GNV.g239 v).branchDiscriminant (5782394961995/1099511627777 : ℝ) := by
  norm_num [value,monomial,rankNarrow005Source,rankNarrow005Denominator,List.ofFn_succ,
    coefficientData,branchDiscriminant,reducedDiscriminant,sturmA,sturmD,
    zeroHessian,infinityHessian,oneBranchDerivative,minusOneDiscriminant,
    zeroYY,zeroYT,infinityYY,infinityYT,localTT,
    monicDiscriminant,monicB,monicC,monicD,monicE,N2Real,N3Real,N4Real,
    quarticDiscriminant,A0,A1,A3,B0,B1,B4,C0,C2,a1,a2,a3,b1,b2,beta,CatalanCore.GNV.g239]
  <;> ring
def rankNarrow005GradientRow : Fin 4 → List ℤ := ![rankNarrow005Row1,rankNarrow005Row2,rankNarrow005Row3,rankNarrow005Row4]
def rankNarrow005GradientBound : Fin 4 → Bounds := ![rankNarrow005Bound1,rankNarrow005Bound2,rankNarrow005Bound3,rankNarrow005Bound4]
def rankNarrow005GradientMass : Fin 4 → ℤ := ![rankNarrow005Mass1,rankNarrow005Mass2,rankNarrow005Mass3,rankNarrow005Mass4]
theorem rankNarrow005_boxSign (x : Fin 4 → ℝ)
    (hc : ∀ j, ‖geometryUnitCentreCoordinate j‖≤(geometryUnitRadius j : ℝ))
    (hx : ∀ s∈Set.Icc (0 : ℝ) 1, ∀ j,
      ‖AffineMap.lineMap geometryUnitCentreCoordinate x s j‖≤(geometryUnitRadius j : ℝ))
    (hxc : ∀ j, |x j-geometryUnitCentreCoordinate j|≤
      (geometryUnitWeight j : ℝ)*((geometryUnitDelta : ℝ)/(geometryUnitScale : ℝ))) :
    0<value rankNarrow005Source (List.ofFn x) := by
  have hS : 0<geometryUnitScale := (of_decide_eq_true geometryUnitShared_checked).1
  have hd : 0≤geometryUnitDelta := (of_decide_eq_true geometryUnitShared_checked).2.1
  have hR : ∀ j, 1≤geometryUnitRadius j := by intro j; fin_cases j <;> decide
  apply dense_gradient_sign rankNarrow005Source rankNarrow005Row0 rankNarrow005GradientRow
    geometryUnitBasis geometryUnitLower geometryUnitBasisMass geometryUnitCentreCoordinate x
    geometryUnitRadius geometryUnitWeight geometryUnitScale geometryUnitDelta
    true rankNarrow005Bound0 rankNarrow005GradientBound rankNarrow005GradientMass hS hd hR
    geometryUnit_centre_bounds geometryUnit_mass rankNarrow005Source_checked rankNarrow005Row0_checked.2.1
  · intro j
    fin_cases j
    · exact rankNarrow005Derivative0_checked
    · exact rankNarrow005Derivative1_checked
    · exact rankNarrow005Derivative2_checked
    · exact rankNarrow005Derivative3_checked
  · intro j
    fin_cases j
    · exact rankNarrow005Row1_checked.2
    · exact rankNarrow005Row2_checked.2
    · exact rankNarrow005Row3_checked.2
    · exact rankNarrow005Row4_checked.2
  · exact hc
  · exact hx
  · exact hxc
  · exact rankNarrow005Sign_checked
#print axioms rankNarrow005_physical
#print axioms rankNarrow005_boxSign

end CatalanCore.Uniform.Root.G239.Curve
