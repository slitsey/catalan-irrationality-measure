/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Algebra.Order.Floor

public section

open Set Filter

namespace Int

/-- The function `t ↦ fract t ^ 2 - fract t` is continuous: `x ^ 2 - x` agrees at `0` and `1`. -/
theorem continuous_fract_sq_sub_fract : Continuous fun t : ℝ ↦ fract t ^ 2 - fract t :=
  ContinuousOn.comp_fract'' (f := fun x : ℝ ↦ x ^ 2 - x) (by fun_prop) (by norm_num)

/-- The function `t ↦ fract t - fract t ^ 2` is continuous: `x - x ^ 2` agrees at `0` and `1`. -/
theorem continuous_fract_sub_fract_sq : Continuous fun t : ℝ ↦ fract t - fract t ^ 2 :=
  continuous_fract_sq_sub_fract.neg.congr fun _ ↦ neg_sub _ _

/-- The function `t ↦ fract t ^ 2 - fract t` has right derivative `2 fract t - 1` at every
point. -/
theorem hasDerivWithinAt_fract_sq_sub_fract (t : ℝ) :
    HasDerivWithinAt (fun u : ℝ ↦ fract u ^ 2 - fract u) (2 * fract t - 1) (Ioi t) t := by
  have hp : HasDerivAt (fun u : ℝ ↦ (u - ⌊t⌋) ^ 2 - (u - ⌊t⌋)) (2 * fract t - 1) t := by
    have h := (((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ)).pow 2).sub
      ((hasDerivAt_id' t).sub_const (⌊t⌋ : ℝ))
    refine h.congr_deriv ?_
    rw [← self_sub_floor]
    ring
  refine hp.hasDerivWithinAt.congr_of_eventuallyEq ?_ (by rw [← self_sub_floor])
  filter_upwards [Ioo_mem_nhdsGT (lt_floor_add_one t)] with u hu
  have hfl : ⌊u⌋ = ⌊t⌋ := by
    rw [floor_eq_iff]
    exact ⟨(floor_le t).trans hu.1.le, hu.2⟩
  rw [← self_sub_floor, hfl]


/-- `0 ≤ fract t - fract t ^ 2`, since `fract t ∈ [0, 1)`. -/
theorem fract_sub_fract_sq_nonneg (t : ℝ) : 0 ≤ fract t - fract t ^ 2 := by
  nlinarith [fract_nonneg t, fract_lt_one t]

/-- `fract t - fract t ^ 2 ≤ 1 / 4`, with equality at half-integers. -/
theorem fract_sub_fract_sq_le (t : ℝ) : fract t - fract t ^ 2 ≤ 1 / 4 := by
  nlinarith [sq_nonneg (fract t - 1 / 2)]

end Int
