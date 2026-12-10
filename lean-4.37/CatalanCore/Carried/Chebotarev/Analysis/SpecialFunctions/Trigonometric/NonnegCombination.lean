/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit true

public section

namespace TauCeti

open Complex

noncomputable section

variable {ι : Type*}

/-- The real trigonometric combination with complex weights `c` and frequencies `m`, evaluated at
a complex phase `z`. On the unit circle `z = exp (θ * I)`, each term `(c i * z ^ m i).re` is a
linear combination of `cos (m i * θ)` and `sin (m i * θ)`. -/
def trigonometricCombination
    (s : Finset ι) (c : ι → ℂ) (m : ι → ℕ) (z : ℂ) : ℝ :=
  ∑ i ∈ s, (c i * z ^ m i).re

/-- The defining finite-sum formula for `trigonometricCombination`. -/
theorem trigonometricCombination_def (s : Finset ι) (c : ι → ℂ) (m : ι → ℕ) (z : ℂ) :
    trigonometricCombination s c m z = ∑ i ∈ s, (c i * z ^ m i).re := (rfl)

/-- A trigonometric combination is the real part of the weighted sum of powers. -/
theorem trigonometricCombination_eq_re_sum (s : Finset ι) (c : ι → ℂ) (m : ι → ℕ) (z : ℂ) :
    trigonometricCombination s c m z = (∑ i ∈ s, c i * z ^ m i).re := by
  rw [trigonometricCombination_def, re_sum]


/-- The assertion that a finite trigonometric combination is nonnegative at every complex phase
on the unit circle. -/
abbrev IsNonnegativeTrigonometricCombination
    (s : Finset ι) (c : ι → ℂ) (m : ι → ℕ) : Prop :=
  ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ trigonometricCombination s c m z


variable {s : Finset ι} {c : ι → ℂ} {m : ι → ℕ}

/-- Nonnegativity of a trigonometric combination on the unit circle extends to the closed unit
disk. -/
theorem trigonometricCombination_nonneg_of_boundary
    (h : IsNonnegativeTrigonometricCombination s c m) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ trigonometricCombination s c m z := by
  -- Apply the maximum modulus principle on the unit disk to `exp (-∑ i ∈ s, c i * w ^ m i)`,
  -- whose norm is `Real.exp (-trigonometricCombination s c m w)`.
  let f : ℂ → ℂ := fun w ↦ exp (-∑ i ∈ s, c i * w ^ m i)
  have hf (w : ℂ) : ‖f w‖ ≤ 1 ↔ 0 ≤ trigonometricCombination s c m w := by
    simp [f, Complex.norm_exp, trigonometricCombination_eq_re_sum]
  refine (hf z).1 <| Complex.norm_le_of_forall_mem_frontier_norm_le
    (Metric.isBounded_ball (x := 0) (r := 1))
    (by fun_prop : Differentiable ℂ f).diffContOnCl (fun w hw ↦ (hf w).2 (h w ?_)) ?_
  · rwa [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hw
  · rwa [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff]

/-- Unit-circle nonnegativity of a trigonometric combination transfers to the Taylor series of
`-log (1 - w)` at the points `w = a * z ^ m i`, for `0 ≤ a < 1` and `z` in the closed unit
disk. -/
theorem sum_re_neg_log_one_sub_nonneg
    (h : IsNonnegativeTrigonometricCombination s c m)
    {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ ∑ i ∈ s, (c i * -log (1 - a * z ^ m i)).re := by
  have haz (i : ι) : ‖(a : ℂ) * z ^ m i‖ < 1 := by
    rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg ha₀]
    exact (mul_le_of_le_one_right ha₀ (pow_le_one₀ (norm_nonneg z) hz)).trans_lt ha₁
  have hsum : HasSum
      (fun n : ℕ ↦ ∑ i ∈ s, (c i * (((a : ℂ) * z ^ m i) ^ n / n)).re)
      (∑ i ∈ s, (c i * -log (1 - a * z ^ m i)).re) :=
    hasSum_sum fun i _ ↦ Complex.hasSum_re ((hasSum_taylorSeries_neg_log (haz i)).mul_left (c i))
  rw [← hsum.tsum_eq]
  refine tsum_nonneg fun n ↦ ?_
  have hrewrite : ∑ i ∈ s, (c i * (((a : ℂ) * z ^ m i) ^ n / n)).re =
      (a ^ n / n) * trigonometricCombination s c m (z ^ n) := by
    simp only [trigonometricCombination_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← re_ofReal_mul]
    congr 1
    push_cast
    ring
  rw [hrewrite]
  exact mul_nonneg (by positivity) <| trigonometricCombination_nonneg_of_boundary h <| by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz

/-! ### Cosine polynomials -/













end

end TauCeti
