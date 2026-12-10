module

public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Asymp1
public import CatalanCore.Uniform.Decay.Machine.RH.Airy.Port.R7.Connect
public import Mathlib

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.AiryProof

open Complex Filter Topology Bornology Set

def phase (z : ℂ) : ℂ := (2 / 3 : ℂ) * z ^ (3 / 2 : ℂ)
def scale : ℂ := (2 * (Real.sqrt Real.pi : ℂ))⁻¹

theorem phase_norm_atTop :
    Tendsto (fun z : ℂ => ‖phase z‖) (cobounded ℂ) atTop := by
  have h := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp
    (tendsto_norm_cobounded_atTop (E := ℂ))
  have h' := h.const_mul_atTop (by norm_num : (0 : ℝ) < 2 / 3)
  convert h' using 1
  funext z
  simp only [phase, norm_mul]
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
    Complex.norm_cpow_real]
  norm_num

theorem normalized_ai {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (harg : ∀ᶠ z in l, |z.arg| ≤ Real.pi - δ) :
    Tendsto (fun z : ℂ => z ^ (1 / 4 : ℂ) * AiryPort.airyAi z * exp (phase z))
      l (𝓝 scale) := by
  have hn : ∀ᶠ z : ℂ in l, 1 ≤ ‖z‖ :=
    hl (eventually_cobounded_le_norm 1)
  have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := hn.mono fun z hz => by
    intro h; norm_num [h] at hz
  have hbound : ∀ᶠ z in l,
      ‖AiryPort.airyAi z / (exp (-(phase z)) * z ^ (-(1 / 4) : ℂ) /
        (2 * (Real.sqrt Real.pi : ℂ))) - 1‖ ≤
      16 / Real.sin (δ / 2) ^ 4 / ‖phase z‖ := by
    filter_upwards [hz, harg] with z hz ha
    exact AiryPort.R7.airy_asymp hz hδ0 hδ ha
  have he : Tendsto (fun z : ℂ =>
      AiryPort.airyAi z / (exp (-(phase z)) * z ^ (-(1 / 4) : ℂ) /
        (2 * (Real.sqrt Real.pi : ℂ)))) l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
      (tendsto_const_nhds.div_atTop (phase_norm_atTop.mono_left hl))
  have hs : (2 * (Real.sqrt Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hc := (tendsto_const_nhds (x := scale)).mul he
  simp only [mul_one] at hc
  apply hc.congr'
  filter_upwards [hz] with z hz
  rw [Complex.cpow_neg, Complex.exp_neg]
  unfold scale
  field_simp

theorem normalized_ai_deriv {l : Filter ℂ} (hl : l ≤ cobounded ℂ) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ Real.pi)
    (harg : ∀ᶠ z in l, |z.arg| ≤ Real.pi - δ) :
    Tendsto (fun z : ℂ => z ^ (-1 / 4 : ℂ) * deriv AiryPort.airyAi z * exp (phase z))
      l (𝓝 (-scale)) := by
  have hn : ∀ᶠ z : ℂ in l, 1 ≤ ‖z‖ :=
    hl (eventually_cobounded_le_norm 1)
  have hz : ∀ᶠ z : ℂ in l, z ≠ 0 := hn.mono fun z hz => by
    intro h; norm_num [h] at hz
  have hbound : ∀ᶠ z in l,
      ‖deriv AiryPort.airyAi z / (-(exp (-(phase z)) * z ^ (1 / 4 : ℂ) /
        (2 * (Real.sqrt Real.pi : ℂ)))) - 1‖ ≤
      147 / Real.sin (δ / 2) ^ 5 / ‖phase z‖ := by
    filter_upwards [hn, harg] with z hn ha
    exact AiryPort.R7.airy_deriv_asymp hn hδ0 hδ ha
  have he : Tendsto (fun z : ℂ =>
      deriv AiryPort.airyAi z / (-(exp (-(phase z)) * z ^ (1 / 4 : ℂ) /
        (2 * (Real.sqrt Real.pi : ℂ))))) l (𝓝 1) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound
      (tendsto_const_nhds.div_atTop (phase_norm_atTop.mono_left hl))
  have hs : (2 * (Real.sqrt Real.pi : ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr Real.pi_pos).ne')
  have hc := (tendsto_const_nhds (x := -scale)).mul he
  simp only [mul_one] at hc
  apply hc.congr'
  filter_upwards [hz] with z hz
  rw [show (-1 / 4 : ℂ) = -(1 / 4) by norm_num, Complex.cpow_neg, Complex.exp_neg]
  unfold scale
  field_simp
  <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.AiryProof
