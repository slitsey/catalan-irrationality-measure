/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

set_option autoImplicit true

public section

open MeasureTheory
open scoped ContDiff FourierTransform

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}
  {μ : Measure V} [μ.HasTemperateGrowth]

/-- The Fourier transform of a smooth compactly supported function is integrable with respect to
any measure of temperate growth, in particular Lebesgue measure. -/
theorem ContDiff.integrable_fourier_of_hasCompactSupport (hf : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : Integrable (𝓕 f) μ := by
  simpa [SchwartzMap.fourier_coe] using (𝓕 (hsupp.toSchwartzMap hf)).integrable (μ := μ)
