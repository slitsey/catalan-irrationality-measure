module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.GlobalJumpLocal

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter Topology Set

theorem cauchy_locally_bounded {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀) {f : ℂ → ℂ} {x : ℝ}
    (hf : AnalyticAt ℂ f (x : ℂ)) (hmatch : ∀ᶠ s : ℝ in 𝓝 x, f₀ s = f (s : ℂ)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (x : ℂ), z.im ≠ 0 → ‖cauchy f₀ z‖ ≤ C := by
  obtain ⟨F, hF, hj⟩ := cauchy_jump hf₀ hf hmatch
  let G : ℂ → ℂ := fun z => 2 * Real.pi * Complex.I * f z
  have hG : ContinuousAt G (x : ℂ) := (analyticAt_const.mul hf).continuousAt
  have hbF : ∀ᶠ z in 𝓝 (x : ℂ), ‖F z‖ < ‖F (x : ℂ)‖ + 1 :=
    hF.continuousAt.norm.eventually (isOpen_Iio.eventually_mem (lt_add_one _))
  have hbG : ∀ᶠ z in 𝓝 (x : ℂ), ‖G z‖ < ‖G (x : ℂ)‖ + 1 :=
    hG.norm.eventually (isOpen_Iio.eventually_mem (lt_add_one _))
  refine ⟨‖F (x : ℂ)‖ + ‖G (x : ℂ)‖ + 2, ?_⟩
  filter_upwards [hbF, hbG] with z hzF hzG
  intro hz
  rcases lt_or_gt_of_ne hz with hz | hz
  · have he : cauchy f₀ z = F z - G z := by
      dsimp only [G]
      linear_combination (hj z).2 hz
    rw [he]
    calc
      ‖F z - G z‖ ≤ ‖F z‖ + ‖G z‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  · rw [(hj z).1 hz]
    linarith [norm_nonneg (G (x : ℂ))]

#print axioms cauchy_locally_bounded

end CatalanCore.Uniform.Decay.Machine.RH.Beta
