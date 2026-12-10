/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

public section

open MeasureTheory Set

namespace TauCeti


/-- On `(a, b)` with `a < b`, the shifted power `t ↦ (t - a) ^ s` is integrable if and only if
`-1 < s`. -/
theorem integrableOn_Ioo_sub_rpow_iff {a b s : ℝ} (hab : a < b) :
    IntegrableOn (fun t : ℝ ↦ (t - a) ^ s) (Ioo a b) ↔ -1 < s := by
  have heq : (fun x : ℝ ↦ x + a) '' Ioo 0 (b - a) = Ioo a b := by
    rw [image_add_const_Ioo, zero_add, sub_add_cancel]
  rw [← heq, (measurePreserving_add_right volume a).integrableOn_image
    (measurableEmbedding_addRight a)]
  simpa [Function.comp_def, add_sub_cancel_right] using
    intervalIntegral.integrableOn_Ioo_rpow_iff (sub_pos.mpr hab)



end TauCeti
