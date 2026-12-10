/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.NumberTheory.LSeries.Deriv

set_option autoImplicit true

public section

namespace LSeriesSummable

open Complex Filter Topology

variable {a : ℕ → ℂ} {s : ℂ}

/-- A Dirichlet series summable at `s` is continuous on the closed half-plane
`{z | s.re ≤ z.re}`, including its boundary line `{z | z.re = s.re}`. When
`s.re = abscissaOfAbsConv a`, Mathlib's `LSeries_differentiableOn` says nothing on that line. -/
theorem continuousOn_LSeries (hs : LSeriesSummable a s) :
    ContinuousOn (LSeries a) {z : ℂ | s.re ≤ z.re} :=
  continuousOn_tsum
    (fun n z _ ↦ (LSeries.hasDerivAt_term a n z).continuousAt.continuousWithinAt)
    (summable_norm_iff.mpr hs) (fun n _ hz ↦ LSeries.norm_term_le_of_re_le_re a hz n)

/-- Approaching a real point of summability `σ` along the real half-line `[σ, ∞)`, the values of
a Dirichlet series converge to its value at `σ`. -/
theorem tendsto_LSeries_nhdsGE {σ : ℝ} (hs : LSeriesSummable a σ) :
    Tendsto (fun τ : ℝ ↦ LSeries a τ) (𝓝[≥] σ) (𝓝 (LSeries a σ)) :=
  (hs.continuousOn_LSeries σ (by simp)).tendsto.comp <|
    continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun τ hτ ↦ by simpa using hτ

end LSeriesSummable

namespace TauCeti.LSeries

open Complex

/-- A Dirichlet series is continuous along any vertical line `{s + t * I | t : ℝ}`. If it is
summable at `s` this is `continuousOn_LSeries`; otherwise it is summable at no point of the line,
so it vanishes identically. -/
theorem continuous_vertical (a : ℕ → ℂ) (s : ℂ) :
    Continuous fun t : ℝ ↦ LSeries a (s + t * I) := by
  by_cases hs : LSeriesSummable a s
  · exact hs.continuousOn_LSeries.comp_continuous (by fun_prop) fun t ↦ by simp
  · have h0 (t : ℝ) : LSeries a (s + t * I) = 0 :=
      LSeries.eq_zero_of_not_LSeriesSummable _ _
        fun h ↦ hs ((LSeriesSummable_iff_of_re_eq_re (by simp)).mp h)
    simp only [h0]
    exact continuous_const

end TauCeti.LSeries
