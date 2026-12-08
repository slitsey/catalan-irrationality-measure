module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign

open Complex

private theorem curveSign_cosh_parts (z : ℂ) :
    (Complex.cosh z).re = Real.cosh z.re * Real.cos z.im ∧
    (Complex.cosh z).im = Real.sinh z.re * Real.sin z.im := by
  have h : Complex.cosh z =
      ((Real.cosh z.re : ℂ) * Real.cos z.im) +
        ((Real.sinh z.re : ℂ) * Real.sin z.im) * I := by
    calc
      Complex.cosh z = Complex.cosh ((z.re : ℂ) + z.im * I) :=
        congrArg Complex.cosh (Complex.re_add_im z).symm
      _ = _ := by
        rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
          ← Complex.ofReal_cosh, ← Complex.ofReal_cos,
          ← Complex.ofReal_sinh, ← Complex.ofReal_sin, mul_assoc]
  constructor
  · rw [h]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
      sub_zero, add_zero, sub_self]
  · rw [h]
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one,
      sub_zero, zero_add, add_zero]

/-- The general complex-denominator test checks both the real axis and its bounded
characteristic segment, using the actual normalized phase at the point. -/
theorem phase_re_eq_zero_iff_cosh_characteristic (z : ℂ) :
    z.re = 0 ↔ (Complex.cosh z).im = 0 ∧ (Complex.cosh z).re ^ 2 ≤ 1 := by
  obtain ⟨hre, him⟩ := curveSign_cosh_parts z
  constructor
  · intro hz
    rw [hre, him, hz, Real.sinh_zero, Real.cosh_zero, zero_mul, one_mul]
    exact ⟨rfl, by nlinarith [Real.cos_sq_add_sin_sq z.im, sq_nonneg (Real.sin z.im)]⟩
  · rintro ⟨h0, hle⟩
    by_contra hne
    have hsin : Real.sin z.im = 0 :=
      (mul_eq_zero.mp (him.symm.trans h0)).resolve_left (Real.sinh_ne_zero.mpr hne)
    have hcos : Real.cos z.im ^ 2 = 1 := by
      simpa [hsin] using Real.cos_sq_add_sin_sq z.im
    rw [hre, mul_pow, hcos, mul_one] at hle
    nlinarith [Real.one_lt_cosh.mpr hne, sq_nonneg (Real.cosh z.re - 1)]

/-- The real-denominator test uses the discriminant in its original
normalization. Negative discriminant is an identity for the real phase. -/
theorem phase_re_eq_zero_iff_real_discriminant {z : ℂ} {N Pi : ℝ} (hPi : Pi ≠ 0)
    (equation : Complex.cosh z * (Pi : ℂ) = (N : ℂ)) :
    z.re = 0 ↔ N ^ 2 - Pi ^ 2 ≤ 0 := by
  have hre : (Complex.cosh z).re * Pi = N := by
    simpa [Complex.mul_re] using congrArg Complex.re equation
  have him : (Complex.cosh z).im = 0 := by
    have h : (Complex.cosh z).im * Pi = 0 := by
      simpa [Complex.mul_im] using congrArg Complex.im equation
    exact (mul_eq_zero.mp h).resolve_right hPi
  have hsq : N ^ 2 = (Complex.cosh z).re ^ 2 * Pi ^ 2 := by rw [← hre, mul_pow]
  rw [phase_re_eq_zero_iff_cosh_characteristic, him, eq_self, true_and, sub_nonpos, hsq,
    mul_le_iff_le_one_left (sq_pos_of_ne_zero hPi)]

/-- Away from discriminant zeros on a real-denominator bank, the sine of the phase
detects exactly whether the characteristic lies in the strict band. -/
theorem phase_sin_ne_zero_iff_discriminant_neg {z : ℂ} {N Pi : ℝ} (hPi : Pi ≠ 0)
    (equation : Complex.cosh z * (Pi : ℂ) = (N : ℂ)) :
    Real.sin z.im ≠ 0 ↔ N ^ 2 - Pi ^ 2 < 0 := by
  obtain ⟨hre, him⟩ := curveSign_cosh_parts z
  have hn : (Complex.cosh z).re * Pi = N := by
    simpa [Complex.mul_re] using congrArg Complex.re equation
  have hi : (Complex.cosh z).im = 0 := by
    have h : (Complex.cosh z).im * Pi = 0 := by
      simpa [Complex.mul_im] using congrArg Complex.im equation
    exact (mul_eq_zero.mp h).resolve_right hPi
  have hsq : N ^ 2 = (Complex.cosh z).re ^ 2 * Pi ^ 2 := by rw [← hn, mul_pow]
  constructor
  · intro hs
    have hz : z.re = 0 := Real.sinh_eq_zero.mp
      ((mul_eq_zero.mp (him.symm.trans hi)).resolve_right hs)
    have hcos : Real.cos z.im ^ 2 < 1 := by
      nlinarith [Real.cos_sq_add_sin_sq z.im, sq_pos_of_ne_zero hs]
    rw [sub_neg, hsq, hre, hz, Real.cosh_zero, one_mul]
    simpa using mul_lt_mul_of_pos_right hcos (sq_pos_of_ne_zero hPi)
  · intro hdisc hsin
    have hcos : Real.cos z.im ^ 2 = 1 := by
      simpa [hsin] using Real.cos_sq_add_sin_sq z.im
    have hz := (phase_re_eq_zero_iff_real_discriminant hPi equation).2 hdisc.le
    have heq : N ^ 2 = Pi ^ 2 := by
      simpa [hre, hz, mul_pow, hcos] using hsq
    exact (ne_of_lt (sub_neg.mp hdisc)) heq

/-- A purely imaginary denominator makes a phase zero of the real part
equivalent to a zero of the characteristic numerator. -/
theorem phase_re_eq_zero_iff_imaginary_denominator {z : ℂ} {N S : ℝ} (hS : S ≠ 0)
    (equation : Complex.cosh z * ((S : ℂ) * I) = (N : ℂ)) :
    z.re = 0 ↔ N = 0 := by
  obtain ⟨hre, him⟩ := curveSign_cosh_parts z
  have hN : -((Complex.cosh z).im * S) = N := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.re equation
  have hRe : (Complex.cosh z).re = 0 := by
    have h : (Complex.cosh z).re * S = 0 := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im equation
    exact (mul_eq_zero.mp h).resolve_right hS
  have hcos : Real.cos z.im = 0 :=
    (mul_eq_zero.mp (hre.symm.trans hRe)).resolve_left (Real.cosh_pos z.re).ne'
  have hsin : Real.sin z.im ≠ 0 := by
    have h := Real.cos_sq_add_sin_sq z.im
    intro hs
    simp [hcos, hs] at h
  rw [← hN, neg_eq_zero, him, mul_eq_zero, or_iff_left hS, mul_eq_zero, or_iff_left hsin,
    Real.sinh_eq_zero]

/-- For algebraic phases, an elimination equation on the marked branch can be
applied to the phase and its conjugate at every zero of the real trace. -/
theorem algebraicPhase_candidate_from_conjugate {z : ℂ} {candidate : Prop}
    (elimination : z + star z = 0 → candidate) (hzero : z.re = 0) : candidate := by
  apply elimination
  apply Complex.ext <;> simp [hzero]


/-- Clearing the derivative identity of the cosine-hyperbolic characteristic.
The marked radical derivative formula in §2 has the same numerator. -/
theorem coshPhase_derivative_numerator {F F' N N' P P' E' : ℂ}
    (phase : Complex.cosh F * P = N)
    (derivative : Complex.sinh F * F' * P + Complex.cosh F * P' = N')
    (squareDeriv : 2 * P * P' = E') :
    2 * P ^ 3 * Complex.sinh F * F' = 2 * P ^ 2 * N' - N * E' := by
  rw [← phase, ← derivative, ← squareDeriv]
  ring

/-- Away from a charged point or discriminant zero, the cleared numerator
detects exactly the vanishing of the marked cosine-hyperbolic derivative. -/
theorem coshPhase_derivative_eq_zero_iff {F F' N N' P P' E' : ℂ}
    (phase : Complex.cosh F * P = N)
    (derivative : Complex.sinh F * F' * P + Complex.cosh F * P' = N')
    (squareDeriv : 2 * P * P' = E') (hp : P ≠ 0) (hs : Complex.sinh F ≠ 0) :
    F' = 0 ↔ 2 * P ^ 2 * N' - N * E' = 0 := by
  have coefficient : 2 * P ^ 3 * Complex.sinh F ≠ 0 :=
    mul_ne_zero (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) (pow_ne_zero 3 hp)) hs
  rw [← coshPhase_derivative_numerator phase derivative squareDeriv, mul_eq_zero,
    or_iff_right coefficient]


end CatalanCore.Uniform.Decay.CurveSign

#print axioms CatalanCore.Uniform.Decay.CurveSign.phase_re_eq_zero_iff_cosh_characteristic
#print axioms CatalanCore.Uniform.Decay.CurveSign.phase_re_eq_zero_iff_real_discriminant
#print axioms CatalanCore.Uniform.Decay.CurveSign.phase_sin_ne_zero_iff_discriminant_neg
#print axioms CatalanCore.Uniform.Decay.CurveSign.phase_re_eq_zero_iff_imaginary_denominator
#print axioms CatalanCore.Uniform.Decay.CurveSign.coshPhase_derivative_eq_zero_iff
