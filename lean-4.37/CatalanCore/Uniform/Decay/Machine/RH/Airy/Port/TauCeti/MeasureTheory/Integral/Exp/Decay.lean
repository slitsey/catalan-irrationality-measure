/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

/- Selected declarations carried from Tau Ceti (https://github.com/TauCetiProject/TauCeti),
revision c30e47e9292789d0adcc1e8e491a42a13bafa15a, file TauCeti/MeasureTheory/Integral/Exp/Decay.lean.
Only the namespace, the imports and the set of retained declarations differ from upstream.
Apache License 2.0; see Port/LICENSE and TAU-CETI.md. -/

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib
public import Mathlib
public import Mathlib
public import Mathlib
public import Mathlib

/-!
# Exponential integrals on the real line and radial exponentials

This file records integrability and evaluation of exponential integrands: on a half-line or the
whole real line, natural powers multiplied by an exponentially decaying factor, the exact rate at
which a bare exponential is integrable on a right half-line, and integrability and the integral
of the two-sided exponential; and, on a finite-dimensional real normed space, integrability of the
radial exponential `exp (-a ‖x‖)` for every additive Haar measure, by integrating in polar
coordinates, and the resulting `Lᵖ` membership of continuous functions decaying at that rate.
The radial exponential then bounds the overlap of two functions that decay exponentially about two
points: it decays exponentially in the distance between the points.

Mathlib supplies the *sufficient* direction of the right-half-line integrability criterion,
`integrableOn_exp_mul_Ioi`, for a negative rate.  `integrableOn_exp_mul_Ioi_iff` adds the converse,
which is what lets a caller describe an exponential-moment domain as an exact set rather than an
inclusion.

## Main results

* `AiryPort.integrableOn_pow_mul_exp_neg_mul_Ioi`: integrability on `(0, ∞)`.
* `AiryPort.integrableOn_rpow_mul_exp_mul_sub_mul_rpow`: integrability of
  `t ^ q * exp (a * t - b * t ^ p)` on `(0, ∞)` when `1 < p`, `-1 < q`, and `0 < b`.
* `AiryPort.integral_pow_mul_exp_neg_mul_Ioi`: evaluation in terms of a factorial.
* `AiryPort.lintegral_ofReal_exp_neg_mul_mul_lintegral`: an iterated exponential integral is a
  Stieltjes-kernel integral.
* `AiryPort.integrableOn_exp_mul_Ioi_iff`: `exp (a * ·)` is integrable on `(c, ∞)` exactly when
  `a < 0`.
* `AiryPort.integrableOn_exp_mul_Iic_iff`: `exp (a * ·)` is integrable on `(-∞, c]` exactly when
  `0 < a`.
* `AiryPort.not_integrableOn_rpow_mul_exp_mul_Ioi`,
  `AiryPort.integrableOn_rpow_mul_exp_mul_Ioi_iff`,
  `AiryPort.integrableOn_rpow_mul_exp_neg_mul_Ioi_of_pos`: `x ↦ x ^ s * exp (a * x)` is not
  integrable on `(c, ∞)` for any `c : ℝ` when `0 < a`, and for `0 < c` is integrable on `(c, ∞)`
  precisely when `a < 0`, or `a = 0` and `s < -1`.
* `AiryPort.integrable_exp_neg_mul_abs`: `exp (-(a * |·|))` is integrable when `0 < a`.
* `AiryPort.memLp_exp_neg_mul_abs`: it lies in every `Lᵖ`.
* `AiryPort.memLp_exp_neg_mul_Ioi`: the decaying exponential `exp (-a t)` lies in every `Lᵖ` of a
  right half-line.
* `AiryPort.integral_exp_neg_mul_abs`: its integral is `2 / a`.
* `AiryPort.lintegral_ofReal_mul_exp_neg_mul_abs`: the same evaluation as a lower Lebesgue integral
  of `c * exp (-(a * |·|))`.
* `AiryPort.eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs`: an integral operator whose kernel is
  bounded by `c * exp (-(a * |t - s|))` is bounded on every `Lᵖ` with norm at most `2 c / a`.
* `AiryPort.integrable_exp_mul_I_mul_exp_neg_mul_abs`: the same times the oscillation
  `exp (b * x * I)`.
* `AiryPort.integrable_one_add_abs_rpow_mul_exp_neg_mul_abs`: `(1 + |·|) ^ K * exp (-(a * |·|))`
  is integrable for every `K : ℝ` when `0 < a`.
* `AiryPort.tendsto_one_add_abs_rpow_mul_exp_neg_mul_abs`: it tends to `0` along `cocompact ℝ`.
* `AiryPort.integrable_exp_neg_mul_norm`: `exp (-(a * ‖·‖))` is integrable on a finite-dimensional
  space when `0 < a`.
* `AiryPort.memLp_exp_neg_mul_norm`: it lies in every `Lᵖ`.
* `Continuous.memLp_of_isBigO_exp_neg_mul_norm`: so does every continuous function which is
  `O(exp (-(a * ‖·‖)))` at infinity.
* `AiryPort.integral_norm_mul_norm_le_mul_exp_neg_mul_norm`: two functions decaying
  exponentially at rates `c₁` and `c₂` about points at distance `‖a‖` overlap, after integration,
  by `O(exp (-(c' ‖a‖)))` for every `0 ≤ c'` with `c' < c₁` and `c' ≤ c₂`, with an explicit
  constant depending only on the two decay constants.
  `AiryPort.exists_integral_mul_le_mul_exp_neg_mul_norm_of_forall_lt` restates the bound for
  nonnegative functions decaying at every rate below a threshold. The pointwise overlap bounds
  are in `AiryPort.Analysis.SpecialFunctions.Exp.Overlap`.
* `AiryPort.integral_mul_le_mul_exp_of_forall_le_norm_sub`: the same for functions decaying in the
  distance to two finite multisets of centres at distance at least `δ` from each other: their
  overlap integral is `O(exp (-(c δ)))`, with a constant depending only on the decay constants and
  the number of centres. It integrates the radial exponentials about finitely many centres,
  `AiryPort.integrable_sum_map_exp_neg_mul_norm_sub` and
  `AiryPort.integral_sum_map_exp_neg_mul_norm_sub`.
* `AiryPort.integrable_norm_mul_norm_comp_add`, `AiryPort.integrable_mul_comp_add`: the overlap of
  an exponentially decaying function with a translate of a bounded one is integrable, and
  `AiryPort.integrable_mul_comp_add_of_forall_lt` restates this for nonnegative functions decaying
  at every rate below a threshold.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AiryPort

/-- Natural powers times an exponentially decaying factor are integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (n : ℕ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ n * Real.exp (-(b * t))) (Set.Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := (1 : ℝ)) (s := (n : ℝ)) (b := b)
    (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) one_pos hb
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using h

/-- For `1 < p`, `-1 < q`, and `0 < b`, a linear drift `a * t` in the exponent is dominated by
`-b * t ^ p`, so `t ^ q * exp (a * t - b * t ^ p)` is integrable on `(0, ∞)`. -/
theorem integrableOn_rpow_mul_exp_mul_sub_mul_rpow {p q b : ℝ} (hp : 1 < p) (hq : -1 < q)
    (hb : 0 < b) (a : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ q * Real.exp (a * t - b * t ^ p)) (Set.Ioi 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set M : ℝ := max 1 ((2 * |a| / b) ^ (p - 1)⁻¹)
  have hmajor : IntegrableOn
      (fun t : ℝ => Real.exp (|a| * M) * (t ^ q * Real.exp (-(b / 2) * t ^ p))) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hq hp0 (half_pos hb)).const_mul _
  refine hmajor.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hexp : a * t - b * t ^ p ≤ |a| * M - b / 2 * t ^ p := by
    have hat : a * t ≤ |a| * t := mul_le_mul_of_nonneg_right (le_abs_self a) ht.le
    rcases le_total t M with htM | hMt
    · have h1 : |a| * t ≤ |a| * M := mul_le_mul_of_nonneg_left htM (abs_nonneg a)
      have h2 : 0 ≤ b / 2 * t ^ p := by positivity
      linarith
    · have h2ab : 2 * |a| / b ≤ t ^ (p - 1) := by
        rcases eq_or_lt_of_le (abs_nonneg a) with ha0 | ha0
        · rw [← ha0, mul_zero, zero_div]; positivity
        · have hbase : 0 < 2 * |a| / b := by positivity
          calc 2 * |a| / b
              = ((2 * |a| / b) ^ (p - 1)⁻¹) ^ (p - 1) := by
                  rw [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hp1.ne', Real.rpow_one]
            _ ≤ M ^ (p - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hp1.le
            _ ≤ t ^ (p - 1) := Real.rpow_le_rpow (by positivity) hMt hp1.le
      have hbt : 2 * |a| ≤ t ^ (p - 1) * b := (div_le_iff₀ hb).mp h2ab
      have hbtp : 2 * (|a| * t) ≤ b * t ^ p := by
        calc 2 * (|a| * t) = (2 * |a|) * t := by ring
          _ ≤ (t ^ (p - 1) * b) * t := mul_le_mul_of_nonneg_right hbt ht.le
          _ = b * (t ^ (p - 1) * t ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
          _ = b * t ^ p := by rw [← Real.rpow_add ht, sub_add_cancel]
      have hM0 : 0 ≤ |a| * M := mul_nonneg (abs_nonneg a) (zero_le_one.trans (le_max_left _ _))
      linarith
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht q) (Real.exp_pos _)),
    mul_left_comm, ← Real.exp_add]
  gcongr
  linarith


end AiryPort
