/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.LSeries.Basic
public import CatalanCore.Carried.Chebotarev.NumberTheory.AbelSummation

set_option autoImplicit true

public section

namespace TauCeti.LSeries

open Asymptotics Filter

variable {a W : ℕ → ℂ} {D : ℝ}

/-- Weighting coefficients with an `O((1 + log n) ^ (-3))` factor leaves a Dirichlet series that
converges at `s = 1`, as soon as the partial sums of `‖a‖` are `O(t log t)`. -/
theorem LSeriesSummable_mul_of_norm_le
    (hgrowth : (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ‖a k‖) =O[atTop] fun t : ℝ ↦ t * Real.log t)
    (hW : ∀ᶠ n : ℕ in atTop, ‖W n‖ ≤ D / (1 + Real.log n) ^ 3) :
    LSeriesSummable (fun n ↦ a n * W n) 1 := by
  refine Summable.of_norm_bounded_eventually_nat
    (g := fun n : ℕ ↦ D * (‖a n‖ / (n * (1 + Real.log n) ^ 3)))
    ((summable_div_mul_one_add_log_cube (fun n ↦ norm_nonneg (a n)) hgrowth).mul_left D) ?_
  filter_upwards [hW, eventually_ge_atTop 1] with n hn hn1
  have hn0 : n ≠ 0 := by omega
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hu : (0 : ℝ) < 1 + Real.log n := by
    have := Real.log_nonneg hn1'
    linarith
  rw [_root_.LSeries.term_of_ne_zero hn0, Complex.cpow_one, norm_div, norm_mul,
    Complex.norm_natCast]
  calc ‖a n‖ * ‖W n‖ / (n : ℝ)
      ≤ ‖a n‖ * (D / (1 + Real.log n) ^ 3) / (n : ℝ) := by gcongr
    _ = D * (‖a n‖ / ((n : ℝ) * (1 + Real.log n) ^ 3)) := by
        have hn' : (n : ℝ) ≠ 0 := hnpos.ne'
        have hu' : (1 : ℝ) + Real.log n ≠ 0 := hu.ne'
        field_simp

end TauCeti.LSeries
