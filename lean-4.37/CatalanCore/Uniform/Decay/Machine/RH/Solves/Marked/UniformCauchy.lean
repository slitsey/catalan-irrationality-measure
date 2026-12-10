module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.LogBound
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Jump

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric MeasureTheory

/-- The terminating Cauchy operator is bounded uniformly by the Lipschitz constant
of a vanishing analytic density. The bound includes points arbitrarily close to either face. -/
theorem uniform_zero_intervalCauchy {R : ℝ} (hR : 0 < R) :
    ∃ A > (0 : ℝ), ∀ {U : Set ℂ}, IsOpen U → (0 : ℂ) ∈ U →
      (∀ t ∈ Icc (0 : ℝ) R, (t : ℂ) ∈ U) →
      ∀ {f : ℂ → ℂ}, AnalyticOnNhd ℂ f U → f 0 = 0 →
      ∀ {L : NNReal}, LipschitzOnWith L f U →
      ∀ z ∈ U, ‖z‖ ≤ R / 2 → z.im ≠ 0 → ‖Beta.intervalCauchy f 0 R z‖ ≤ A * L := by
  obtain ⟨K, hKpos, hK⟩ := zero_log_factor_bound hR
  refine ⟨R + K + 1, by positivity, ?_⟩
  intro U hU h0 hab f hf hf0 L hL z hz hzN him
  have hrem : ‖∫ t in Icc (0 : ℝ) R, dslope f (t : ℂ) z‖ ≤ (L : ℝ) * R := by
    calc
      _ ≤ (L : ℝ) * volume.real (Icc (0 : ℝ) R) :=
        norm_setIntegral_le_of_norm_le_const (by simp [Real.volume_Icc])
          (fun t ht => Beta.norm_dslope_le_of_lipschitzOn hU hf hL (hab t ht) hz)
      _ = _ := by simp [Measure.real, Real.volume_Icc, hR.le]
  have hD : ‖dslope f 0 z‖ ≤ (L : ℝ) := Beta.norm_dslope_le_of_lipschitzOn hU hf hL h0 hz
  have hlog := hK z hzN
  have hfactor : f z = z * dslope f 0 z := by
    simpa only [sub_zero, smul_eq_mul] using (sub_smul_dslope_of_zero hf0 z).symm
  rw [Beta.intervalCauchy_decomposition hf hR.le hab him, Beta.integral_real_sub_inv 0 R him]
  simp only [Complex.ofReal_zero, zero_sub]
  rw [hfactor]
  have heq : z * dslope f 0 z * (Complex.log ((R : ℂ) - z) - Complex.log (-z)) =
      dslope f 0 z * (z * (Complex.log ((R : ℂ) - z) - Complex.log (-z))) := by ring
  rw [heq]
  calc
    _ ≤ ‖∫ t in Icc (0 : ℝ) R, dslope f (t : ℂ) z‖ +
        ‖dslope f 0 z‖ * ‖z * (Complex.log ((R : ℂ) - z) - Complex.log (-z))‖ := by
      simpa only [norm_mul] using norm_add_le (∫ t in Icc (0 : ℝ) R, dslope f (t : ℂ) z)
        (dslope f 0 z * (z * (Complex.log ((R : ℂ) - z) - Complex.log (-z))))
    _ ≤ (L : ℝ) * R + (L : ℝ) * K := add_le_add hrem (mul_le_mul hD hlog (norm_nonneg _) L.coe_nonneg)
    _ ≤ (R + K + 1) * L := by nlinarith [L.coe_nonneg]

/-- The interval primitive is exactly the whole-line primitive of its truncated density. -/
theorem cauchy_indicator_segment (f : ℂ → ℂ) {R : ℝ} (hR : 0 ≤ R) (z : ℂ) :
    Beta.cauchy ((Icc (0 : ℝ) R).indicator (fun t : ℝ => f (t : ℂ))) z =
      Beta.intervalCauchy f 0 R z := by
  classical
  have heq : (fun t : ℝ => (Icc (0 : ℝ) R).indicator (fun t => f (t : ℂ)) t * ((t : ℂ) - z)⁻¹) =
      (Icc (0 : ℝ) R).indicator (fun t : ℝ => f (t : ℂ) * ((t : ℂ) - z)⁻¹) := by
    funext t
    by_cases ht : t ∈ Icc (0 : ℝ) R <;> simp [ht]
  unfold Beta.cauchy Beta.intervalCauchy
  rw [heq, integral_indicator measurableSet_Icc, intervalIntegral.integral_of_le hR,
    ← integral_Icc_eq_integral_Ioc]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
