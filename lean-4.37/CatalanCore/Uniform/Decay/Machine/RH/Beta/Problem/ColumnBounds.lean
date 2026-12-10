module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.ColumnLipschitz
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.EndpointVanish

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open Filter Topology Set Metric MeasureTheory Bornology

theorem columnCauchy_local_bound {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    ∃ B : ℝ, ∀ z : ℂ, z.im ≠ 0 → ‖z‖ < 3 → ‖columnCauchy p t k e z‖ ≤ B := by
  obtain ⟨L, hL⟩ := exists_lipschitz_columnDensity hp t k e he he'
  obtain ⟨ha, hb⟩ := columnDensity_endpoints hp t k e
  obtain ⟨B, hB⟩ := cauchy_interval_lipschitz_bound (by norm_num : (0 : ℝ) ≤ 1) hL ha hb 4
  refine ⟨‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ * B, ?_⟩
  intro z hz hn
  unfold columnCauchy cauchyAlong
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply hB z hz
  · simpa only [Complex.ofReal_zero, zero_sub, norm_neg] using (hn.le.trans (by norm_num : (3 : ℝ) ≤ 4))
  · have hh := norm_sub_le (1 : ℂ) z
    norm_num only [norm_one] at hh
    simpa only [Complex.ofReal_one] using (show ‖(1 : ℂ) - z‖ ≤ 4 by linarith)

theorem columnCauchy_endpoint_pole_vanish {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {c : ℝ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    Tendsto (fun z : ℂ => (z - (c : ℂ)) * columnCauchy p t k e z)
      (𝓝 (c : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}) (𝓝 0) := by
  obtain ⟨B, hB⟩ := columnCauchy_local_bound hp t k e he he'
  have hcn : ‖(c : ℂ)‖ < 3 := by rcases hc with rfl | rfl | rfl <;> norm_num
  apply pole_vanish_of_norm_bound (C := B)
  have hevent : ∀ᶠ z : ℂ in 𝓝 (c : ℂ), ‖z‖ < 3 :=
    continuous_norm.continuousAt.eventually (isOpen_Iio.eventually_mem hcn)
  filter_upwards [hevent] with z hz
  exact fun hi => hB z hi hz

theorem tendsto_columnCauchy_zero {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    Tendsto (columnCauchy p t k e) (cobounded ℂ) (𝓝 0) := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  change Tendsto (fun z => (2 * Real.pi * Complex.I : ℂ)⁻¹ *
    cauchyAlong (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal (columnDensity p t k e) z) _ _
  simpa only [mul_zero] using (tendsto_cauchyAlong_zero
    (integrable_columnDensity hp t k e he he') hsource).const_mul ((2 * Real.pi * Complex.I : ℂ)⁻¹)

theorem analyticAt_columnCauchy_outside {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {x : ℝ}
    (hx : x < 0 ∨ 1 < x) : AnalyticAt ℂ (columnCauchy p t k e) (x : ℂ) := by
  let δ : ℝ := if x < 0 then -x else x - 1
  have hδ : 0 < δ := by
    rcases hx with hx | hx
    · simpa only [δ, if_pos hx] using neg_pos.mpr hx
    · simpa only [δ, if_neg (show ¬x < 0 by linarith)] using sub_pos.mpr hx
  have hsep : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), δ ≤ ‖(s : ℂ) - (x : ℂ)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [δ]
    rcases hx with hx | hx
    · rw [if_pos hx, abs_of_nonneg (by linarith [hs.1])]
      linarith [hs.1]
    · rw [if_neg (by linarith), abs_of_nonpos (by linarith [hs.2])]
      linarith [hs.2]
  exact analyticAt_const.mul (analyticAt_cauchyAlong Complex.continuous_ofReal.aestronglyMeasurable
    (integrable_columnDensity hp t k e he he') hδ hsep)

#print axioms columnCauchy_endpoint_pole_vanish
#print axioms analyticAt_columnCauchy_outside

end CatalanCore.Uniform.Decay.Machine.RH.Beta
