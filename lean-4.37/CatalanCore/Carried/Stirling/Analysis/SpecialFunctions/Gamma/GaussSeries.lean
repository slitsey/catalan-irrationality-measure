/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

-- Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
-- Only declarations required by sector Stirling are retained.

public import CatalanCore.Carried.TauCetiGaussSeries
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.HalfPlane
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import all CatalanCore.Carried.TauCetiGaussSeries

public section

open Complex Real Filter Set Topology Asymptotics

namespace Complex



















private theorem tendsto_log_add_natCast_sub_log (s : ℂ) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - Complex.log (((N : ℝ) + 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hiR : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hi : Tendsto (fun N : ℕ ↦ ((N : ℂ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_ofNat,
      ofReal_zero] using continuous_ofReal.continuousAt.tendsto.comp hiR
  let z : ℕ → ℂ := fun N ↦ 1 + (s - 2) * ((N : ℂ) + 2)⁻¹
  have hz : Tendsto z atTop (𝓝 (1 : ℂ)) := by
    simpa only [z, mul_zero, add_zero] using (hi.const_mul (s - 2)).const_add 1
  have hl : Tendsto (fun N : ℕ ↦ Complex.log (z N)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_clog one_mem_slitPlane).tendsto.comp hz
  have heq (N : ℕ) : s + N = z N * (((N : ℝ) + 2 : ℝ) : ℂ) := by
    dsimp [z]
    push_cast
    have hn : (N : ℂ) + 2 ≠ 0 := by
      intro hn
      have h := congrArg Complex.re hn
      norm_num at h
      linarith [Nat.cast_nonneg (α := ℝ) N]
    field_simp
    ring
  refine hl.congr' ?_
  filter_upwards [hz.eventually_ne one_ne_zero] with N hnz
  rw [heq N, Complex.log_mul_ofReal ((N : ℝ) + 2) (by positivity) (z N) hnz,
    ofReal_log (by positivity : (0 : ℝ) ≤ (N : ℝ) + 2)]
  ring

/-- Euler–Gauss limit representation of the digamma function: for every non-pole `s`
(`∀ n : ℕ, s ≠ -n`), `log (s + N) - ∑_{k ≤ N} (s + k)⁻¹ → ψ(s)` as `N → ∞`. -/
theorem tendsto_log_add_sub_sum_inv_add {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(n : ℂ)) :
    Tendsto (fun N : ℕ ↦ Complex.log (s + N) - ∑ k ∈ Finset.Icc 0 N, (s + k)⁻¹)
      atTop (𝓝 (digamma s)) := by
  have hsum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), gaussTerm s n) atTop
      (𝓝 (digamma s + Real.eulerMascheroniConstant)) := by
    have htsum : ∑' n : ℕ, gaussTerm s n = digamma s + Real.eulerMascheroniConstant := by
      rw [digamma_eq_gaussSeries_regular hs, gaussSeries]
      ring
    simpa only [Function.comp_def, htsum] using
      (summable_gaussTerm s).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hpsi : Tendsto (fun N : ℕ ↦
      digamma (((N : ℝ) + 2 : ℝ) : ℂ) - Complex.log (((N : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 0) :=
    tendsto_psi_error.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have h := (((hsum.add (tendsto_log_add_natCast_sub_log s)).sub hpsi).sub_const
    (Real.eulerMascheroniConstant : ℂ))
  convert h using 1
  · ext N
    have hg := gaussTerm_sum s hs (N + 1)
    have hd := digamma_apply_add_nat hs (N + 1)
    rw [Nat.range_succ_eq_Icc_zero] at hd
    have hN2 : (((N + 1 : ℕ) : ℂ) + 1) = (((N : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hN2, hd] at hg
    linear_combination -hg
  · simp

end Complex
