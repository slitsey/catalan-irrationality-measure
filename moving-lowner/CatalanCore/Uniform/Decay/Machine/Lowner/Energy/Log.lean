module

public import CatalanCore.Decay.SignedEnergy

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy

open MeasureTheory Set
open CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy

noncomputable def logKernel (p : ℂ × ℂ) : ℝ := Real.log ‖p.1 - p.2‖

theorem pot_integrable_right {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Integrable logKernel (μ.prod ν)) : Integrable (potC ν) μ :=
  h.integral_prod_left

theorem pot_integrable_left {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Integrable logKernel (μ.prod ν)) : Integrable (potC μ) ν := by
  apply h.integral_prod_right.congr
  exact ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun x => by
    simp only [logKernel, potC, norm_sub_rev])

/-- Fubini cancels the mixed logarithmic energy. This is the same symmetry
used in SignedEnergy.pairInt_swap', now in the iterated-potential form. -/
theorem mixed_swap {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : Integrable logKernel (μ.prod ν)) :
    (∫ z, potC ν z ∂μ) = ∫ z, potC μ z ∂ν := by
  unfold potC
  have hf : Integrable (Function.uncurry (fun z u : ℂ => Real.log ‖z-u‖)) (μ.prod ν) := h
  rw [integral_integral_swap hf]
  exact integral_congr_ae (ae_of_all _ fun y =>
    integral_congr_ae (ae_of_all _ fun x => by simp only [norm_sub_rev]))

theorem imag_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] {b A α : ℝ}
    (h : BallMajA μ b A α) : Integrable (fun z : ℂ => |z.im|) μ := by
  apply Integrable.mono' (integrable_const b) Complex.continuous_im.abs.aestronglyMeasurable
  filter_upwards [h.ae_mem] with z hz
  simpa only [Real.norm_eq_abs, abs_abs] using (Complex.abs_im_le_norm z).trans hz

theorem finite_of_ball {μ : Measure ℂ} {b A α : ℝ} (h : BallMajA μ b A α) :
    IsFiniteMeasure μ := by
  constructor
  calc
    μ univ = μ (Metric.closedBall (0:ℂ) b ∪ (Metric.closedBall (0:ℂ) b)ᶜ) := by
      rw [union_compl_self]
    _ ≤ μ (Metric.closedBall (0:ℂ) b) + μ (Metric.closedBall (0:ℂ) b)ᶜ := measure_union_le _ _
    _ = μ (Metric.closedBall (0:ℂ) b) := by rw [h.supp,add_zero]
    _ ≤ ENNReal.ofReal (A*b^α) := h.maj 0 b h.b_pos.le
    _ < ⊤ := ENNReal.ofReal_lt_top

end CatalanCore.Uniform.Decay.Machine.Lowner.Energy


