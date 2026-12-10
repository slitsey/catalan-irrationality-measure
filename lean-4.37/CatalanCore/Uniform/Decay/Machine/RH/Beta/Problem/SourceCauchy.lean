module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.NegativeChange

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

theorem tau_neg (z : ℝ) : tau (-z) = -tau z := by
  simp only [tau, inv_neg, ← neg_add, neg_div]

theorem integrable_tauCauchy {F : ℝ → ℂ} (hF : Integrable F) {z : ℂ}
    (hz : z.im ≠ 0) : Integrable (fun s : ℝ => F s * ((tau s : ℂ) - z)⁻¹) := by
  apply integrable_cauchyAlong measurable_tau.aestronglyMeasurable hF (abs_pos.mpr hz)
  apply ae_of_all
  intro s
  simpa only [Complex.sub_im, Complex.ofReal_im, Complex.zero_im, zero_sub, abs_neg] using
    Complex.abs_im_le_norm ((tau s : ℂ) - z)

theorem integral_tauCauchy {F : ℝ → ℂ} (hF : Integrable F) {z : ℂ}
    (hz : z.im ≠ 0) :
    (∫ s : ℝ, F s * ((tau s : ℂ) - z)⁻¹) =
      (∫ u in Ioi (1 : ℝ), positivePushforward F u * ((u : ℂ) - z)⁻¹) +
      ∫ u in Ioi (1 : ℝ), positivePushforward (fun s => F (-s)) u * ((-u : ℂ) - z)⁻¹ := by
  rw [integral_split_source (integrable_tauCauchy hF hz)]
  congr 1
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [positivePushforward, tau_outerReal hu, tau_innerReal hu,
      smul_mul_assoc, add_mul]
  · apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    simp only [positivePushforward, tau_neg, tau_outerReal hu, tau_innerReal hu,
      Complex.ofReal_neg, smul_mul_assoc, add_mul]

#print axioms integral_tauCauchy

end CatalanCore.Uniform.Decay.Machine.RH.Beta
