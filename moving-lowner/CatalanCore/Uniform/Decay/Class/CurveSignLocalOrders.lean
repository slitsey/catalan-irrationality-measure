module

public import CatalanCore.Uniform.Decay.Class.CurveSignBoundary
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

structure ComplexCoefficientRow where
  real : Nat
  imag : Nat
  realComparison : Nat
  imagComparison : Nat

def ComplexCoefficientRow.Bound (row : ComplexCoefficientRow) (value : Nat → ℝ)
    (coefficient : ℂ) : Prop :=
  value row.real = coefficient.re ∧ value row.imag = coefficient.im

/-- Derivatives below the first nonzero derivative, in increasing order. Using
derivatives instead of Taylor coefficients does not change the vanishing order. -/
structure VanishingOrderData where
  preceding : List ComplexCoefficientRow
  leading : ComplexCoefficientRow

def VanishingOrderData.Bound (data : VanishingOrderData) (value : Nat → ℝ)
    (f : ℂ → ℂ) : Prop :=
  (∀ i : Fin data.preceding.length,
    (data.preceding.get i).Bound value (iteratedDeriv i.val f 0)) ∧
  data.leading.Bound value (iteratedDeriv data.preceding.length f 0)

def LocalOrderCheck.comparisonWithZero (values : BoundaryValueData)
    (zeroIndex scalar receipt : Nat) : Option Ordering :=
  match values.comparisons.toList[receipt]? with
  | some c =>
    if c.lhs = scalar ∧ c.rhs = zeroIndex then some c.relation else none
  | none => none

private theorem comparisonWithZero_sound {values : BoundaryValueData} {value : Nat → ℝ}
    (hvalues : values.Correct value) {zeroIndex scalar receipt : Nat} {relation : Ordering}
    (read : LocalOrderCheck.comparisonWithZero values zeroIndex scalar receipt = some relation) :
    Ordered relation (value scalar) (value zeroIndex) := by
  cases hComparison : values.comparisons.toList[receipt]? with
  | none => simp [LocalOrderCheck.comparisonWithZero, hComparison] at read
  | some c =>
    by_cases hIndices : c.lhs = scalar ∧ c.rhs = zeroIndex
    · have hOrder : c.relation = relation := by
        simpa [LocalOrderCheck.comparisonWithZero, hComparison, hIndices] using read
      simpa only [hOrder, hIndices.1, hIndices.2] using
        hvalues c (List.mem_of_getElem? hComparison)
    · simp [LocalOrderCheck.comparisonWithZero, hComparison, hIndices] at read

def LocalOrderCheck.checkCoefficientZero (values : BoundaryValueData) (zeroIndex : Nat)
    (row : ComplexCoefficientRow) : Bool :=
  decide (LocalOrderCheck.comparisonWithZero values zeroIndex row.real row.realComparison = some .eq) &&
  decide (LocalOrderCheck.comparisonWithZero values zeroIndex row.imag row.imagComparison = some .eq)

private theorem checkCoefficientZero_sound {values : BoundaryValueData} {value : Nat → ℝ}
    (hvalues : values.Correct value) {zeroIndex : Nat} (hzero : value zeroIndex = 0)
    {row : ComplexCoefficientRow} {coefficient : ℂ} (bound : row.Bound value coefficient)
    (accepted : LocalOrderCheck.checkCoefficientZero values zeroIndex row = true) : coefficient = 0 := by
  rw [LocalOrderCheck.checkCoefficientZero, Bool.and_eq_true] at accepted
  have hre : value row.real = value zeroIndex :=
    comparisonWithZero_sound hvalues (relation := .eq) (of_decide_eq_true accepted.1)
  have him : value row.imag = value zeroIndex :=
    comparisonWithZero_sound hvalues (relation := .eq) (of_decide_eq_true accepted.2)
  apply Complex.ext
  · simpa only [Complex.zero_re, ← bound.1, ← hzero] using hre
  · simpa only [Complex.zero_im, ← bound.2, ← hzero] using him

def LocalOrderCheck.checkStrictSign (relation : Option Ordering) : Bool :=
  decide (relation = some .lt) || decide (relation = some .gt)

private theorem checkStrictSign_sound {values : BoundaryValueData} {value : Nat → ℝ}
    (hvalues : values.Correct value) {zeroIndex scalar receipt : Nat} (hzero : value zeroIndex = 0)
    (accepted : LocalOrderCheck.checkStrictSign (LocalOrderCheck.comparisonWithZero values zeroIndex scalar receipt) = true) :
    value scalar ≠ 0 := by
  simp only [LocalOrderCheck.checkStrictSign, Bool.or_eq_true_iff, decide_eq_true_eq] at accepted
  rcases accepted with accepted | accepted
  · have h : value scalar < value zeroIndex := comparisonWithZero_sound hvalues accepted
    rw [hzero] at h
    exact ne_of_lt h
  · have h : value zeroIndex < value scalar := comparisonWithZero_sound hvalues accepted
    rw [hzero] at h
    exact ne_of_gt h

def LocalOrderCheck.checkCoefficientNonzero (values : BoundaryValueData) (zeroIndex : Nat)
    (row : ComplexCoefficientRow) : Bool :=
  LocalOrderCheck.checkStrictSign (LocalOrderCheck.comparisonWithZero values zeroIndex row.real row.realComparison) ||
  LocalOrderCheck.checkStrictSign (LocalOrderCheck.comparisonWithZero values zeroIndex row.imag row.imagComparison)

private theorem checkCoefficientNonzero_sound {values : BoundaryValueData} {value : Nat → ℝ}
    (hvalues : values.Correct value) {zeroIndex : Nat} (hzero : value zeroIndex = 0)
    {row : ComplexCoefficientRow} {coefficient : ℂ} (bound : row.Bound value coefficient)
    (accepted : LocalOrderCheck.checkCoefficientNonzero values zeroIndex row = true) : coefficient ≠ 0 := by
  rw [LocalOrderCheck.checkCoefficientNonzero, Bool.or_eq_true_iff] at accepted
  intro h
  rcases accepted with hre | him
  · exact checkStrictSign_sound hvalues hzero hre (by simpa [h] using bound.1)
  · exact checkStrictSign_sound hvalues hzero him (by simpa [h] using bound.2)

def LocalOrderCheck.checkVanishingOrder (values : BoundaryValueData) (zeroIndex : Nat)
    (data : VanishingOrderData) : Bool :=
  data.preceding.all (LocalOrderCheck.checkCoefficientZero values zeroIndex) &&
    LocalOrderCheck.checkCoefficientNonzero values zeroIndex data.leading

private theorem checkVanishingOrder_sound {values : BoundaryValueData} {value : Nat → ℝ}
    (hvalues : values.Correct value) {zeroIndex : Nat} (hzero : value zeroIndex = 0)
    {data : VanishingOrderData} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (bound : data.Bound value f) (accepted : LocalOrderCheck.checkVanishingOrder values zeroIndex data = true) :
    analyticOrderAt f 0 = data.preceding.length := by
  rw [LocalOrderCheck.checkVanishingOrder, Bool.and_eq_true, List.all_eq_true] at accepted
  apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).2
  refine ⟨fun k hk => ?_, checkCoefficientNonzero_sound hvalues hzero bound.2 accepted.2⟩
  let i : Fin data.preceding.length := ⟨k, hk⟩
  exact checkCoefficientZero_sound hvalues hzero (bound.1 i)
    (accepted.1 _ (List.get_mem _ i))

structure InteriorOrderRow where
  mark : Nat
  phase : VanishingOrderData
  projectionDerivative : VanishingOrderData
  differentialOrder : Nat

structure LocalOrderData where
  zero : Nat
  interior : Array InteriorOrderRow

/-- For each local mark, use its normalized uniformizer centered at zero. -/
def LocalOrderData.Bound (data : LocalOrderData) (value : Nat → ℝ)
    (phase projection : Nat → ℂ → ℂ) : Prop :=
  value data.zero = 0 ∧
  ∀ row ∈ data.interior.toList,
    row.phase.Bound value (phase row.mark) ∧
    row.projectionDerivative.Bound value (deriv (projection row.mark))

def LocalOrderData.Correct (data : LocalOrderData) (phase projection : Nat → ℂ → ℂ) : Prop :=
  ∀ row ∈ data.interior.toList,
    analyticOrderAt (phase row.mark) 0 = row.phase.preceding.length ∧
    analyticOrderAt (deriv (projection row.mark)) 0 = row.projectionDerivative.preceding.length ∧
    analyticOrderAt (fun t => phase row.mark t * deriv (projection row.mark) t) 0 =
      row.differentialOrder

/-- Check finite orders of the phase and of the derivative of the projection. -/
def checkLocalOrders (values : BoundaryValueData) (data : LocalOrderData) : Bool :=
  data.interior.toList.all fun row =>
    LocalOrderCheck.checkVanishingOrder values data.zero row.phase &&
    LocalOrderCheck.checkVanishingOrder values data.zero row.projectionDerivative &&
    decide (row.differentialOrder =
      row.phase.preceding.length + row.projectionDerivative.preceding.length)

/-- The local differential is `phase(t) * deriv projection t`, including at a
ramification point. Orders of the two analytic factors add. -/
theorem checkLocalOrders_sound (values : BoundaryValueData) (data : LocalOrderData)
    (value : Nat → ℝ) (phase projection : Nat → ℂ → ℂ)
    (bound : data.Bound value phase projection) (hvalues : values.Correct value)
    (analytic : ∀ row ∈ data.interior.toList,
      AnalyticAt ℂ (phase row.mark) 0 ∧ AnalyticAt ℂ (projection row.mark) 0)
    (accepted : checkLocalOrders values data = true) :
    data.Correct phase projection := by
  simp only [checkLocalOrders, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at accepted
  intro row hRow
  have checked := accepted row hRow
  have hbound := bound.2 row hRow
  obtain ⟨hf, hz⟩ := analytic row hRow
  have hphase := checkVanishingOrder_sound hvalues bound.1 hf hbound.1 checked.1.1
  have hproj := checkVanishingOrder_sound hvalues bound.1 hz.deriv hbound.2 checked.1.2
  refine ⟨hphase, hproj, ?_⟩
  change analyticOrderAt (phase row.mark * deriv (projection row.mark)) 0 = _
  rw [analyticOrderAt_mul hf hz.deriv, hphase, hproj, checked.2, Nat.cast_add]

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.checkLocalOrders_sound
