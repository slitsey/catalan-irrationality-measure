/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
Carried from Tau Ceti commit c30e47e9292789d0adcc1e8e491a42a13bafa15a (Apache-2.0).
The import paths and retained declaration set are adjusted for the
Chebotarev carry. Retained statements and proofs are from the pinned source.
-/
module

public import CatalanCore.Carried.Chebotarev.Analysis.Fourier.Integrable
public import CatalanCore.Carried.Chebotarev.MeasureTheory.Integral.Exp.Damped
public import CatalanCore.Carried.Chebotarev.NumberTheory.LSeries.WienerIkehara.Fourier

set_option autoImplicit true

public section

namespace TauCeti.LSeries

open Complex Filter FourierTransform MeasureTheory Real Set
open scoped ContDiff Topology

variable {a : ℕ → ℂ} {psi : ℝ → ℂ} {G : ℂ → ℂ} {A : ℂ} {x : ℝ}

/-! ### The Dirichlet series -/

/-- As `sigma` decreases to `1`, the Fourier-weighted Dirichlet series converges to its value on
the boundary line, provided the weighted series is summable there. -/
theorem tendsto_tsum_term_mul_fourier (hFsum : LSeriesSummable
    (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) 1) :
    Tendsto (fun sigma : ℝ ↦ ∑' n : ℕ,
        _root_.LSeries.term a sigma n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n : ℕ, _root_.LSeries.term a 1 n * 𝓕 psi (1 / (2 * π) * Real.log (n / x)))) := by
  have hterm (s : ℂ) (n : ℕ) :
      _root_.LSeries.term a s n * 𝓕 psi (1 / (2 * π) * Real.log (n / x)) =
        _root_.LSeries.term
          (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) s n := by
    by_cases hn : n = 0
    · simp [_root_.LSeries.term, hn]
    · simp only [_root_.LSeries.term, hn, ite_false]
      ring
  have h := LSeriesSummable.tendsto_LSeries_nhdsGE
    (a := fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) (σ := 1)
    (by simpa using hFsum)
  rw [Complex.ofReal_one] at h
  simp only [hterm]
  exact h.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-! ### The integral along the vertical line -/

/-- As `sigma` decreases to `1`, the integral of `G` along the vertical line `Re s = sigma`
against a compactly supported test function converges to the same integral along the boundary
line, because the integrand is confined to a compact box on which `G` is continuous. -/
theorem tendsto_integral_vertical (hx : 0 < x) (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hpsi : Integrable psi) (hsupp : HasCompactSupport psi) :
    Tendsto (fun sigma : ℝ ↦ ∫ t : ℝ, G (sigma + t * I) * psi t * (x : ℂ) ^ (t * I))
      (𝓝[>] 1) (𝓝 (∫ t : ℝ, G (1 + t * I) * psi t * (x : ℂ) ^ (t * I))) := by
  have hmem {sigma : ℝ} (hsigma : 1 ≤ sigma) (t : ℝ) :
      (sigma : ℂ) + t * I ∈ {z : ℂ | 1 ≤ z.re} := by simpa using hsigma
  have hcompact : IsCompact ((fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Icc 1 2 ×ˢ tsupport psi)) :=
    (isCompact_Icc.prod hsupp).image (by fun_prop)
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn <| hG.mono <| by
    rintro _ ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩
    exact hmem hs.1 t
  have hxnorm (t : ℝ) : ‖(x : ℂ) ^ (t * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp
  have hxpow : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [hx])
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ C * ‖psi t‖) ?_ ?_
    (hpsi.norm.const_mul C) (.of_forall fun t ↦ ?_)
  · filter_upwards [self_mem_nhdsWithin] with sigma hsigma
    exact ((hG.comp_continuous (by fun_prop) (hmem (le_of_lt hsigma))).aestronglyMeasurable.mul
      hpsi.aestronglyMeasurable).mul hxpow.aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with sigma hsigma
    filter_upwards with t
    by_cases ht : psi t = 0
    · simp [ht]
    · have hmemK : (sigma : ℂ) + t * I ∈
          (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + p.2 * I) '' (Icc 1 2 ×ˢ tsupport psi) :=
        ⟨(sigma, t), ⟨⟨hsigma.1.le, hsigma.2⟩, subset_tsupport _ ht⟩, rfl⟩
      calc ‖G (sigma + t * I) * psi t * (x : ℂ) ^ (t * I)‖
          = ‖G (sigma + t * I)‖ * ‖psi t‖ := by
            rw [norm_mul, norm_mul, hxnorm t, mul_one]
        _ ≤ C * ‖psi t‖ := mul_le_mul_of_nonneg_right (hC _ hmemK) (norm_nonneg _)
  · have hmem1 : (1 : ℂ) + t * I ∈ {z : ℂ | 1 ≤ z.re} := by simp
    refine Filter.Tendsto.mul_const _ (Filter.Tendsto.mul_const _ ?_)
    refine Filter.Tendsto.comp (hG.continuousWithinAt hmem1) ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((by fun_prop : Continuous fun sigma : ℝ ↦ (sigma : ℂ) + t * I).tendsto' 1 _
        (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with sigma hsigma
    exact hmem (le_of_lt hsigma) t

/-! ### The identity on the boundary line -/

/-- The Fourier identity of `tsum_term_mul_fourier_sub_pole_eq_integral` on the boundary line
`Re s = 1`. The Dirichlet series is tested against an integrable, compactly supported `psi`, and
the pole term has lost its exponential damping.

The principal analytic inputs for the passage to the limit are that the Fourier-weighted series
is summable at `s = 1`, the Fourier transform of `psi` is integrable on the half-line, and the
pole-subtracted remainder `G` extends continuously to `Re s ≥ 1`. The additional hypotheses make
`x` positive, supply the interior identity through the formula for `G` and summability of the
original series, and give the integrability and compact support of the test function. -/
theorem tsum_term_mul_fourier_sub_pole_eq_integral_boundary (hx : 0 < x)
    (hG : ContinuousOn G {z : ℂ | 1 ≤ z.re})
    (hG' : ∀ z : ℂ, 1 < z.re → G z = LSeries a z - A / (z - 1))
    (hsum : ∀ sigma : ℝ, 1 < sigma → LSeriesSummable a sigma)
    (hpsi : Integrable psi) (hsupp : HasCompactSupport psi)
    (hFint : IntegrableOn (fun u : ℝ ↦ 𝓕 psi (u / (2 * π))) (Ici (-Real.log x)))
    (hFsum : LSeriesSummable
      (fun n : ℕ ↦ a n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) 1) :
    (∑' n : ℕ, _root_.LSeries.term a 1 n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) -
        A * ∫ u in Ici (-Real.log x), 𝓕 psi (u / (2 * π)) =
      ∫ t : ℝ, G (1 + t * I) * psi t * (x : ℂ) ^ (t * I) := by
  have key (sigma : ℝ) (hsigma : 1 < sigma) :
      (∑' n : ℕ, _root_.LSeries.term a sigma n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) -
          A * (((x ^ (1 - sigma) : ℝ) : ℂ) * ∫ u in Ici (-Real.log x),
            (Real.exp (-u * (sigma - 1)) : ℂ) * 𝓕 psi (u / (2 * π))) =
        ∫ t : ℝ, G (sigma + t * I) * psi t * (x : ℂ) ^ (t * I) := by
    rw [← mul_assoc]
    exact tsum_term_mul_fourier_sub_pole_eq_integral
      (fun t ↦ hG' _ (by simpa using hsigma)) hpsi hx hsigma (hsum sigma hsigma)
  refine tendsto_nhds_unique (l := 𝓝[>] (1 : ℝ)) (f := fun sigma : ℝ ↦
    (∑' n : ℕ, _root_.LSeries.term a sigma n * 𝓕 psi (1 / (2 * π) * Real.log (n / x))) -
      A * (((x ^ (1 - sigma) : ℝ) : ℂ) * ∫ u in Ici (-Real.log x),
        (Real.exp (-u * (sigma - 1)) : ℂ) * 𝓕 psi (u / (2 * π)))) ?_ ?_
  · have hrpow : Tendsto (fun sigma : ℝ ↦ ((x ^ (1 - sigma) : ℝ) : ℂ)) (𝓝[>] 1) (𝓝 1) := by
      have hcont : Continuous fun sigma : ℝ ↦ ((x ^ (1 - sigma) : ℝ) : ℂ) := by
        simp only [Real.rpow_def_of_pos hx]
        fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    have hint := (tendsto_setIntegral_exp_smul hFint).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
    simpa only [Complex.real_smul, one_mul] using
      (tendsto_tsum_term_mul_fourier hFsum).sub ((hrpow.mul hint).const_mul A)
  · refine (tendsto_integral_vertical hx hG hpsi hsupp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with sigma hsigma
    exact (key sigma hsigma).symm


end TauCeti.LSeries
