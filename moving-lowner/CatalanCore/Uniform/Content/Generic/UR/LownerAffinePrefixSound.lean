module

public import CatalanCore.Uniform.Content.Generic.UR.LownerAffineDigitScaleSound
public import Mathlib.Algebra.BigOperators.Ring.List
import all CatalanCore.Uniform.Content.Generic.UR.LownerAffineFormula

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.Content.Generic.UR

private def readAffineDigit (linear derivative : Bool) (a : AffineDigit) : ℤ :=
  let pair := if derivative then a.derivative else a.value
  if linear then pair.2 else pair.1

private theorem readAffineDigit_plus (linear derivative : Bool) (a b : AffineDigit) :
    readAffineDigit linear derivative (a.plus b) =
      readAffineDigit linear derivative a + readAffineDigit linear derivative b := by
  cases linear <;> cases derivative <;> rfl

private theorem readAffineDigit_fold (linear derivative : Bool)
    (step : ℕ → AffineDigit) (xs : List ℕ) (a : AffineDigit) :
    ((readAffineDigit linear derivative (xs.foldl (fun v k => v.plus (step k)) a) : ℤ) : ℚ) =
      (readAffineDigit linear derivative a : ℚ) +
        (xs.map fun k => (readAffineDigit linear derivative (step k) : ℚ)).sum := by
  induction xs generalizing a with
  | nil => simp
  | cons k xs ih =>
    simp only [List.foldl_cons, ih, readAffineDigit_plus, Int.cast_add, List.map_cons, List.sum_cons]
    rw [add_assoc]

/-- Each coefficient of a computed prefix is the exact scaled sum of the
corresponding value or derivative terms. This is the actual strict scan used
by the symbolic joint reader. -/
theorem affinePrefix_scaled (t : AffineTerm) (n d dh j : ℕ)
    (hj : j ≤ n) (hPhase : 0 < t.phase)
    (hWeight : t.weight.1.den ∣ dh ∧ t.weight.2.den ∣ dh)
    (hDigits : ∀ k < n, ∀ r, r = 1 ∨ r = 2 →
      (t.phase.den * k + t.phase.num.natAbs) ^ r ∣ d)
    (linear derivative : Bool) :
    let c := if linear then t.weight.2 else t.weight.1
    let digit := ((affinePrefix n d dh t)[j]?).getD AffineDigit.zero
    (readAffineDigit linear derivative digit : ℚ) =
      (d : ℚ) * (dh : ℚ) *
        ((List.range j).map fun k : ℕ =>
          if derivative then -(c / ((k : ℚ) + t.phase) ^ 2) else c / ((k : ℚ) + t.phase)).sum := by
  let c := if linear then t.weight.2 else t.weight.1
  let w : TwoCoefficients :=
    (t.weight.1.num * (dh / t.weight.1.den : ℕ), t.weight.2.num * (dh / t.weight.2.den : ℕ))
  let step (k : ℕ) : AffineDigit :=
    let f := t.phase.den * k + t.phase.num.natAbs
    ⟨scaleCoeffs ((d / f : ℕ) * t.phase.den) w,
      scaleCoeffs (-((d / (f * f) : ℕ) * t.phase.den ^ 2 : ℤ)) w⟩
  let term (k : ℕ) : ℚ :=
    if derivative then -(c / ((k : ℚ) + t.phase) ^ 2) else c / ((k : ℚ) + t.phase)
  change (readAffineDigit linear derivative (((affineScan (fun v k => v.plus (step k))
    AffineDigit.zero (List.range n))[j]?).getD AffineDigit.zero) : ℚ) =
      (d : ℚ) * (dh : ℚ) * ((List.range j).map term).sum
  rw [affineScan_eq, List.getElem?_scanl, List.length_range, ite_eq_left hj, Option.getD_some]
  rw [List.take_range, Nat.min_eq_left hj, readAffineDigit_fold]
  have hz : readAffineDigit linear derivative AffineDigit.zero = 0 := by
    cases linear <;> cases derivative <;> rfl
  simp only [hz, Int.cast_zero, zero_add]
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have hk' := (List.mem_range.mp hk).trans_le hj
  have hBase (r : ℕ) (hr : r = 1 ∨ r = 2) :
      (((((d / ((t.phase.den * k + t.phase.num.natAbs) ^ r) : ℕ) *
        t.phase.den ^ r : ℕ) : ℤ) * (c.num * (dh / c.den : ℕ) : ℤ) : ℤ) : ℚ) =
        (d : ℚ) * (dh : ℚ) * (c / ((k : ℚ) + t.phase) ^ r) := by
    apply affine_scaled_pole_digit _ _ hPhase _ _ _ _ ?_ (hDigits k hk' r hr)
    cases linear with
    | false => simpa [c] using hWeight.1
    | true => simpa [c] using hWeight.2
  cases linear <;> cases derivative
  · simpa [readAffineDigit, step, w, term, c, scaleCoeffs] using hBase 1 (Or.inl rfl)
  · simpa [readAffineDigit, step, w, term, c, scaleCoeffs, pow_two, neg_mul, mul_neg] using
      congrArg Neg.neg (hBase 2 (Or.inr rfl))
  · simpa [readAffineDigit, step, w, term, c, scaleCoeffs] using hBase 1 (Or.inl rfl)
  · simpa [readAffineDigit, step, w, term, c, scaleCoeffs, pow_two, neg_mul, mul_neg] using
      congrArg Neg.neg (hBase 2 (Or.inr rfl))

#print axioms affinePrefix_scaled

end CatalanCore.Uniform.Content.Generic.UR
