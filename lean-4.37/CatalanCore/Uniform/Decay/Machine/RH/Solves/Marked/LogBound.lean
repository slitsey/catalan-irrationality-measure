module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.LogEndpoint

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Metric

/-- The logarithmic endpoint factor is uniformly bounded on a smaller fixed disc. -/
theorem zero_log_factor_bound {R : ℝ} (hR : 0 < R) :
    ∃ K > (0 : ℝ), ∀ z : ℂ, ‖z‖ ≤ R / 2 →
      ‖z * (Complex.log ((R : ℂ) - z) - Complex.log (-z))‖ ≤ K := by
  let S : Set ℂ := closedBall 0 (R / 2)
  let W : ℂ → ℝ := fun z => ‖z‖ * (|Real.log ‖(R : ℂ) - z‖| + Real.pi) +
    |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi
  have hne : ∀ z ∈ S, ‖(R : ℂ) - z‖ ≠ 0 := by
    intro z hz hn
    have hzR : z = (R : ℂ) := (sub_eq_zero.mp (norm_eq_zero.mp hn)).symm
    have hzN : ‖z‖ ≤ R / 2 := by simpa [S, mem_closedBall, dist_eq_norm] using hz
    rw [hzR, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR] at hzN
    linarith
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖(R : ℂ) - z‖) S :=
    (continuous_const.sub continuous_id).norm.continuousOn.log hne
  have hm : Continuous (fun z : ℂ => |‖z‖ * Real.log ‖z‖|) :=
    (Real.continuous_mul_log.comp continuous_norm).abs
  have hW : ContinuousOn W S :=
    ((continuous_norm.continuousOn.mul (hl.abs.add continuousOn_const)).add hm.continuousOn).add
      (continuous_norm.continuousOn.mul continuousOn_const)
  have hScompact : IsCompact S := isCompact_closedBall 0 (R / 2)
  obtain ⟨K, hK⟩ := hScompact.bddAbove_image hW
  refine ⟨max K 0 + 1, by positivity, ?_⟩
  intro z hz
  have hzS : z ∈ S := by simpa [S, mem_closedBall, dist_eq_norm] using hz
  have hWz : W z ≤ max K 0 + 1 := by
    have := hK (mem_image_of_mem W hzS)
    linarith [le_max_left K 0]
  have hlog (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
    calc
      _ ≤ |(Complex.log w).re| + |(Complex.log w).im| := Complex.norm_le_abs_re_add_abs_im _
      _ = |Real.log ‖w‖| + |Complex.arg w| := by rw [Complex.log_re, Complex.log_im]
      _ ≤ _ := add_le_add le_rfl (Complex.abs_arg_le_pi w)
  have hleft : ‖z * Complex.log ((R : ℂ) - z)‖ ≤
      ‖z‖ * (|Real.log ‖(R : ℂ) - z‖| + Real.pi) := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hlog _) (norm_nonneg _)
  have hright : ‖z * Complex.log (-z)‖ ≤ |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi := by
    simpa only [norm_mul, norm_neg] using Beta.norm_mul_log_le (-z)
  calc
    _ = ‖z * Complex.log ((R : ℂ) - z) - z * Complex.log (-z)‖ := by rw [mul_sub]
    _ ≤ ‖z * Complex.log ((R : ℂ) - z)‖ + ‖z * Complex.log (-z)‖ := norm_sub_le _ _
    _ ≤ W z := by dsimp [W]; linarith
    _ ≤ _ := hWz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
