module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.JumpLocal
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Separated

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Complex

theorem cauchy_decomposition {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f : ℂ → ℂ} {a b : ℝ} (hle : a ≤ b)
    (hmatch : ∀ t ∈ Icc a b, f₀ t = f (t : ℂ)) {z : ℂ} (hz : z.im ≠ 0) :
    cauchy f₀ z = intervalCauchy f a b z +
      cauchyAlong (volume.restrict (Icc a b)ᶜ) (fun t : ℝ => (t : ℂ)) f₀ z := by
  have hpart : (∫ t in Icc a b, f₀ t * ((t : ℂ) - z)⁻¹) = intervalCauchy f a b z := by
    unfold intervalCauchy
    rw [intervalIntegral.integral_of_le hle, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    change f₀ t * ((t : ℂ) - z)⁻¹ = f (t : ℂ) * ((t : ℂ) - z)⁻¹
    rw [hmatch t ht]
  unfold cauchy cauchyAlong
  rw [← hpart]
  exact (integral_add_compl measurableSet_Icc (integrable_cauchy hf₀ hz)).symm

theorem analyticAt_cauchy_compl_interval {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {a b x : ℝ} (ha : a < x) (hb : x < b) :
    AnalyticAt ℂ (cauchyAlong (volume.restrict (Icc a b)ᶜ)
      (fun t : ℝ => (t : ℂ)) f₀) (x : ℂ) := by
  let δ : ℝ := min (x - a) (b - x)
  have hδ : 0 < δ := lt_min (sub_pos.mpr ha) (sub_pos.mpr hb)
  have hd : ∀ᵐ (t : ℝ) ∂(volume.restrict (Icc a b)ᶜ), δ ≤ ‖(t : ℂ) - (x : ℂ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with t ht
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have ht' : t < a ∨ b < t := by simpa only [mem_compl_iff, mem_Icc, not_and_or, not_le] using ht
    rcases ht' with ht' | ht'
    · have hm : δ ≤ x - a := min_le_left _ _
      have habs := neg_le_abs (t - x)
      linarith
    · have hm : δ ≤ b - x := min_le_right _ _
      have habs := le_abs_self (t - x)
      linarith
  exact analyticAt_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable hf₀.integrableOn hδ hd

/-- Local analytic continuation of a whole-line Cauchy transform. -/
theorem cauchy_jump_of_interval {f₀ : ℝ → ℂ} (hf₀ : Integrable f₀)
    {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : AnalyticOnNhd ℂ f U)
    {L : NNReal} (hL : LipschitzOnWith L f U) {a b x : ℝ}
    (hab : ∀ t ∈ Icc a b, (t : ℂ) ∈ U) (hmatch : ∀ t ∈ Icc a b, f₀ t = f (t : ℂ))
    (ha : a < x) (hb : x < b) (hx : (x : ℂ) ∈ U) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ z : ℂ,
      (0 < z.im → cauchy f₀ z = F z) ∧
      (z.im < 0 → cauchy f₀ z + 2 * Real.pi * I * f z = F z) := by
  obtain ⟨F, hF, hrel⟩ := intervalCauchy_jump hU hf hL hab ha hb hx
  let R := cauchyAlong (volume.restrict (Icc a b)ᶜ) (fun t : ℝ => (t : ℂ)) f₀
  refine ⟨fun z => F z + R z, hF.add (analyticAt_cauchy_compl_interval hf₀ ha hb), ?_⟩
  intro z
  constructor
  · intro hz
    rw [cauchy_decomposition hf₀ (ha.trans hb).le hmatch (ne_of_gt hz), (hrel z).1 hz]
  · intro hz
    rw [cauchy_decomposition hf₀ (ha.trans hb).le hmatch (ne_of_lt hz)]
    change intervalCauchy f a b z + R z + 2 * Real.pi * I * f z = F z + R z
    linear_combination (hrel z).2 hz

#print axioms cauchy_jump_of_interval

end CatalanCore.Uniform.Decay.Machine.RH.Beta
