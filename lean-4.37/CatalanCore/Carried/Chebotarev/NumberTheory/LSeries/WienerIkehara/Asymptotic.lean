/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import CatalanCore.Carried.Chebotarev.Analysis.Fourier.RiemannLebesgue
public import CatalanCore.Carried.Chebotarev.NumberTheory.LSeries.WienerIkehara.Limit

set_option autoImplicit true

public section

namespace TauCeti.LSeries

open Complex Filter FourierTransform MeasureTheory Real Set
open scoped ContDiff Topology

variable {a : ℕ → ℂ} {psi : ℝ → ℂ} {G : ℂ → ℂ} {A : ℂ}

/-- As the scale `x` tends to infinity, the Fourier-weighted Dirichlet series on the line
`Re s = 1` and the contribution of the pole term `A / (s - 1)` at `s = 1` differ by `o(1)`.

This is the Riemann--Lebesgue lemma applied to the boundary identity
`tsum_term_mul_fourier_sub_pole_eq_integral_boundary`, whose right-hand side is an integral
against the oscillating factor `x ^ (it)`. The test function is only required to be integrable
and compactly supported, with its Fourier transform integrable on the half-line `Ici (-log x)`
for all large `x`, which is where the limit reads that identity off. -/
theorem tendsto_tsum_term_mul_fourier_sub_pole_atTop
    (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hG' : ∀ z : ℂ, 1 < z.re → G z = LSeries a z - A / (z - 1))
    (hsum : ∀ sigma : ℝ, 1 < sigma → LSeriesSummable a sigma)
    (hpsi : Integrable psi) (hsupp : HasCompactSupport psi)
    (hFint : ∀ᶠ x : ℝ in atTop,
      IntegrableOn (fun u : ℝ ↦ 𝓕 psi (u / (2 * π))) (Ici (-Real.log x)))
    (hFsum : ∀ᶠ x : ℝ in atTop, LSeriesSummable
      (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) 1) :
    Tendsto (fun x : ℝ ↦
        (∑' n : ℕ, _root_.LSeries.term a 1 n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) -
          A * ∫ u in Ici (-Real.log x), 𝓕 psi (u / (2 * π))) atTop (𝓝 0) := by
  refine Tendsto.congr' ?_
    (tendsto_integral_cpow_mul_I_smul_atTop fun t : ℝ ↦ G (1 + t * I) * psi t)
  filter_upwards [eventually_gt_atTop 0, hFint, hFsum] with x hx hxint hxsum
  simpa only [smul_eq_mul, mul_comm] using
    (tsum_term_mul_fourier_sub_pole_eq_integral_boundary hx hG hG' hsum hpsi hsupp
      hxint hxsum).symm


/-- **The smoothed Wiener--Ikehara asymptotic.** The Fourier-weighted Dirichlet series on the line
`Re s = 1` tends to `2π * A * psi 0`, where `A` is the coefficient of the pole term `A / (s - 1)`
that the continuous boundary remainder `G` subtracts off. The hypotheses allow `A = 0`, in which
case no pole is asserted and the limit is `0`.

The factor `2π` is the Jacobian of the scaling `u ↦ u / 2π` that the parameterization
`s = 1 + it` forces on the Fourier variable; by Fourier inversion the limiting pole contribution
is `A * ∫ u : ℝ, 𝓕 psi (u / 2π) = 2π * A * psi 0`. The inversion step is what asks for the
integrability of `𝓕 psi` and the continuity of `psi` at the single point `0`. -/
theorem tendsto_tsum_term_mul_fourier_atTop
    (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hG' : ∀ z : ℂ, 1 < z.re → G z = LSeries a z - A / (z - 1))
    (hsum : ∀ sigma : ℝ, 1 < sigma → LSeriesSummable a sigma)
    (hpsi : Integrable psi) (hsupp : HasCompactSupport psi) (hF : Integrable (𝓕 psi))
    (hpsi0 : ContinuousAt psi 0)
    (hFsum : ∀ᶠ x : ℝ in atTop, LSeriesSummable
      (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) 1) :
    Tendsto (fun x : ℝ ↦
        ∑' n : ℕ, _root_.LSeries.term a 1 n * 𝓕 psi (1 / (2 * π) * Real.log (n / x)))
      atTop (𝓝 (2 * (π : ℂ) * A * psi 0)) := by
  have hint : Integrable fun u : ℝ ↦ 𝓕 psi (u / (2 * π)) := hF.comp_div (by positivity)
  have hIci : Tendsto (fun x : ℝ ↦ ∫ u in Ici (-Real.log x), 𝓕 psi (u / (2 * π))) atTop
      (𝓝 (∫ u : ℝ, 𝓕 psi (u / (2 * π)))) :=
    AECover.integral_tendsto_of_countably_generated
      (aecover_Ici (tendsto_neg_atTop_atBot.comp Real.tendsto_log_atTop)) hint
  have htotal : (∫ v : ℝ, 𝓕 psi v) = psi 0 := by
    have hinv : 𝓕⁻ (𝓕 psi) 0 = psi 0 := hpsi.fourierInv_fourier_eq hF hpsi0
    rw [Real.fourierInv_eq] at hinv
    simpa using hinv
  have hvalue : (∫ u : ℝ, 𝓕 psi (u / (2 * π))) = 2 * (π : ℂ) * psi 0 := by
    rw [Measure.integral_comp_div, htotal, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
      real_smul]
    push_cast
    ring
  have hconst : 2 * (π : ℂ) * A * psi 0 = A * ∫ u : ℝ, 𝓕 psi (u / (2 * π)) := by
    rw [hvalue]
    ring
  have hpole : Tendsto (fun x : ℝ ↦ A * ∫ u in Ici (-Real.log x), 𝓕 psi (u / (2 * π))) atTop
      (𝓝 (2 * (π : ℂ) * A * psi 0)) := by
    rw [hconst]
    exact hIci.const_mul A
  simpa using (tendsto_tsum_term_mul_fourier_sub_pole_atTop hG hG' hsum hpsi hsupp
    (.of_forall fun _ ↦ hint.integrableOn) hFsum).add hpole

/-- The smoothed Wiener--Ikehara asymptotic for a smooth, compactly supported test function,
whose regularity supplies its integrability, the integrability of its Fourier transform and its
continuity at `0`. -/
theorem tendsto_tsum_term_mul_fourier_atTop_of_contDiff
    (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hG' : ∀ z : ℂ, 1 < z.re → G z = LSeries a z - A / (z - 1))
    (hsum : ∀ sigma : ℝ, 1 < sigma → LSeriesSummable a sigma)
    (hpsi : ContDiff ℝ ∞ psi) (hsupp : HasCompactSupport psi)
    (hFsum : ∀ᶠ x : ℝ in atTop, LSeriesSummable
      (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) 1) :
    Tendsto (fun x : ℝ ↦
        ∑' n : ℕ, _root_.LSeries.term a 1 n * 𝓕 psi (1 / (2 * π) * Real.log (n / x)))
      atTop (𝓝 (2 * (π : ℂ) * A * psi 0)) :=
  tendsto_tsum_term_mul_fourier_atTop hG hG' hsum
    (hpsi.continuous.integrable_of_hasCompactSupport hsupp) hsupp
    (hpsi.integrable_fourier_of_hasCompactSupport hsupp)
    hpsi.continuous.continuousAt hFsum

end TauCeti.LSeries
