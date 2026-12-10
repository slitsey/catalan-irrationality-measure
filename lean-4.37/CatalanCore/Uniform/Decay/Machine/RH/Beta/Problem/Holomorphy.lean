/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: The Tau Ceti contributors.
Source: TauCeti/Analysis/Complex/ParametricIntegralHolomorphy.lean.
Only the one-complex-variable proof is copied; all imports below are project/Mathlib imports.
-/
module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Function MeasureTheory Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem hasDerivAt_integral_of_dominated_of_differentiableOn {F : ℂ → α → E} {U : Set ℂ}
    {w₀ : ℂ} {bound : α → ℝ} (hU : IsOpen U) (hw₀ : w₀ ∈ U)
    (hF_meas : ∀ w ∈ U, AEStronglyMeasurable (F w) μ)
    (h_bound : ∀ᵐ a ∂μ, ∀ w ∈ U, ‖F w a‖ ≤ bound a) (bound_integrable : Integrable bound μ)
    (h_diff : ∀ᵐ a ∂μ, DifferentiableOn ℂ (F · a) U) :
    HasDerivAt (fun w ↦ ∫ a, F w a ∂μ) (∫ a, deriv (F · a) w₀ ∂μ) w₀ := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU w₀ hw₀
  have hr2 : 0 < r / 2 := half_pos hr
  -- Closed discs of radius `r / 2` around points of `ball w₀ (r / 2)` lie in `U`.
  have hsub : ∀ w ∈ ball w₀ (r / 2), closedBall w (r / 2) ⊆ U := fun w hw ζ hζ ↦ by
    rw [mem_ball] at hw
    rw [mem_closedBall] at hζ
    exact hrU (mem_ball.mpr (by linarith [dist_triangle ζ w w₀]))
  -- The derivative at `w₀` is an almost everywhere limit of measurable difference quotients.
  have hF'_meas : AEStronglyMeasurable (fun a ↦ deriv (F · a) w₀) μ := by
    set v : ℕ → ℂ := fun n ↦ w₀ + ((r / 2 / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hpos (n : ℕ) : 0 < r / 2 / ((n : ℝ) + 1) := by positivity
    have hv (n : ℕ) : v n ∈ U := hrU <| by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (hpos n).le]
      exact (div_le_self hr2.le (by simp)).trans_lt (half_lt_self hr)
    have hvt : Tendsto v atTop (𝓝[≠] w₀) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have h : Tendsto (fun n : ℕ ↦ r / 2 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [mul_zero, mul_one_div] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (r / 2)
        have h' : Tendsto v atTop (𝓝 (w₀ + ((0 : ℝ) : ℂ))) :=
          tendsto_const_nhds.add ((Complex.continuous_ofReal.tendsto 0).comp h)
        rwa [Complex.ofReal_zero, add_zero] at h'
      · exact fun heq ↦ (hpos n).ne'
          (Complex.ofReal_eq_zero.mp (add_left_cancel (heq.trans (add_zero w₀).symm)))
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n a ↦ slope (F · a) w₀ (v n)) (fun n ↦ ?_) ?_
    · simp only [slope_def_module]
      exact ((hF_meas _ (hv n)).sub (hF_meas w₀ hw₀)).const_smul _
    · filter_upwards [h_diff] with a ha
      exact (hasDerivAt_iff_tendsto_slope.mp
        ((ha w₀ hw₀).differentiableAt (hU.mem_nhds hw₀)).hasDerivAt).comp hvt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds w₀ hr2)
    (F' := fun w a ↦ deriv (F · a) w) (bound := fun a ↦ bound a / (r / 2))
    (eventually_of_mem (hU.mem_nhds hw₀) hF_meas)
    (bound_integrable.mono' (hF_meas w₀ hw₀) (h_bound.mono fun a ha ↦ ha w₀ hw₀))
    hF'_meas ?_ (bound_integrable.div_const _) ?_).2
  · filter_upwards [h_bound, h_diff] with a hb hd w hw
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr2
      (hd.diffContOnCl_ball (hsub w hw)) fun ζ hζ ↦ hb ζ (hsub w hw (sphere_subset_closedBall hζ))
  · filter_upwards [h_diff] with a hd w hw
    exact (hd.differentiableAt (hU.mem_nhds (hsub w hw (mem_closedBall_self hr2.le)))).hasDerivAt


#print axioms hasDerivAt_integral_of_dominated_of_differentiableOn

end CatalanCore.Uniform.Decay.Machine.RH.Beta
