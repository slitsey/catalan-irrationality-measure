module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Disc.Contour

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
open Set Filter Topology MeasureTheory Complex
open scoped NNReal

/-- A continuous integrand along a Lipschitz path is integrable against the a.e. velocity. -/
theorem pathIntegral_integrable {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {f : ℂ → ℂ} (hf : ContinuousOn (fun s => f (γ s)) (Icc (0 : ℝ) 1)) :
    IntervalIntegrable (fun s : ℝ => f (γ s) * deriv γ s) volume 0 1 := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let M := |B| + 1
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hb : ∀ s ∈ Icc (0 : ℝ) 1, ‖f (γ s)‖ ≤ M := by
    intro s hs
    exact (hB s hs).trans (by dsimp [M]; linarith [le_abs_self B])
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hi : Integrable (fun _ : ℝ => M * (Λ : ℝ)) (volume.restrict (Icc (0 : ℝ) 1)) := integrable_const _
  apply hi.mono' (hf.integrableOn_Icc.aestronglyMeasurable.mul
    (aestronglyMeasurable_deriv γ (volume.restrict (Icc (0 : ℝ) 1))))
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  change ‖f (γ s) * deriv γ s‖ ≤ M * (Λ : ℝ)
  rw [norm_mul]
  exact mul_le_mul (hb s hs) (norm_deriv_le_of_lipschitz hγ) (norm_nonneg _) hM

theorem pathIntegral_add {γ : ℝ → ℂ} {Λ : ℝ≥0} (hγ : LipschitzWith Λ γ)
    {f g : ℂ → ℂ} (hf : ContinuousOn (fun s => f (γ s)) (Icc (0 : ℝ) 1))
    (hg : ContinuousOn (fun s => g (γ s)) (Icc (0 : ℝ) 1)) :
    pathIntegral γ (fun z => f z + g z) = pathIntegral γ f + pathIntegral γ g := by
  simp only [pathIntegral, add_mul]
  exact intervalIntegral.integral_add (pathIntegral_integrable hγ hf) (pathIntegral_integrable hγ hg)

end CatalanCore.Uniform.Decay.Machine.RH.Beta.DiscProof
