module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Compile
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Fast.Packing

/-- The stored row table is checked once against the specialized monomials.
Only two homogeneous Horner traversals remain in each piece. -/
theorem compileNumerator_value (p : PreparedPolynomial) (tNum yNum : Circuit)
    (td yd : ℕ) (τ : ℂ) (htd : 0 < td) (hyd : 0 < yd)
    (ht : ∀ m ∈ p.terms, m.tDegree ≤ p.tDegree)
    (hy : ∀ m ∈ p.terms, m.yDegree ≤ p.yDegree) :
    (compileNumerator p tNum yNum td yd).evaluate GaussianInt.toComplex τ =
      (td : ℂ)^(denseTLength p.rows) * (yd : ℂ)^p.rows.length *
        (p.terms.map fun m => GaussianInt.toComplex m.coefficient *
          (tNum.evaluate GaussianInt.toComplex τ / td)^m.tDegree *
          (yNum.evaluate GaussianInt.toComplex τ / yd)^m.yDegree).sum := by
  rw [compileNumerator,compileDense_value _ _ _ _ _ _ htd hyd,p.rows_eq,coefficientRows_value]

/-- Dividing by the compiled denominator recovers exactly the specialized rational
polynomial, including its common coefficient denominator and both input scales. -/
theorem compileNumerator_div_value (p : PreparedPolynomial) (tNum yNum : Circuit)
    (td yd : ℕ) (τ : ℂ) (htd : 0 < td) (hyd : 0 < yd)
    (ht : ∀ m ∈ p.terms, m.tDegree ≤ p.tDegree)
    (hy : ∀ m ∈ p.terms, m.yDegree ≤ p.yDegree) :
    (compileNumerator p tNum yNum td yd).evaluate GaussianInt.toComplex τ /
        (compiledDenominator p td yd : ℂ) =
      (p.terms.map fun m => GaussianInt.toComplex m.coefficient *
        (tNum.evaluate GaussianInt.toComplex τ / td)^m.tDegree *
        (yNum.evaluate GaussianInt.toComplex τ / yd)^m.yDegree).sum / (p.denominator : ℂ) := by
  rw [compileNumerator_value p tNum yNum td yd τ htd hyd ht hy]
  simp only [compiledDenominator, Nat.cast_mul, Nat.cast_pow]
  have ht0 : (td : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt htd)
  have hy0 : (yd : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hyd)
  by_cases hp : (p.denominator : ℂ) = 0
  · simp [hp]
  · field_simp [ht0, hy0, hp]
    <;> ring

/-- Consumer-facing form: each specialized monomial carries its own copy of the
common coefficient denominator. No nonzero-denominator hypothesis is needed. -/
theorem compileNumerator_specialized_value (p : PreparedPolynomial) (tNum yNum : Circuit)
    (td yd : ℕ) (τ : ℂ) (htd : 0 < td) (hyd : 0 < yd)
    (hdeg : ∀ m ∈ p.terms, m.tDegree ≤ p.tDegree ∧ m.yDegree ≤ p.yDegree) :
    (compileNumerator p tNum yNum td yd).evaluate GaussianInt.toComplex τ /
        (compiledDenominator p td yd : ℂ) =
      (p.terms.map fun m => (GaussianInt.toComplex m.coefficient / (p.denominator : ℂ)) *
        (tNum.evaluate GaussianInt.toComplex τ / (td : ℂ))^m.tDegree *
        (yNum.evaluate GaussianInt.toComplex τ / (yd : ℂ))^m.yDegree).sum := by
  rw [compileNumerator_div_value p tNum yNum td yd τ htd hyd
    (fun m hm => (hdeg m hm).1) (fun m hm => (hdeg m hm).2)]
  induction p.terms with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons, add_div, ih]
    congr 1
    ring

#print axioms compileNumerator_specialized_value
#print axioms compileNumerator_value
#print axioms compileNumerator_div_value

end CatalanCore.Uniform.Decay.Machine.Fast.Packing


