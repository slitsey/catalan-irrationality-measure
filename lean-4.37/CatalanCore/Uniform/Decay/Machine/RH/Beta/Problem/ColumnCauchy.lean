module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Column

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter Topology Complex Bornology

noncomputable def columnCauchy (p : Tuple) (t k : ℂ) (e : ℤ) (τ : ℂ) : ℂ :=
  (2 * Real.pi * I)⁻¹ * cauchyAlong (volume.restrict (Icc (0 : ℝ) 1))
    (fun s : ℝ => (s : ℂ)) (columnDensity p t k e) τ

theorem differentiableOn_columnCauchy {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) :
    DifferentiableOn ℂ (columnCauchy p t k e) {τ | τ.im ≠ 0} := by
  intro τ hτ
  have hd : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), |τ.im| ≤ ‖(s : ℂ) - τ‖ := by
    apply ae_of_all
    intro s
    simpa only [sub_im, ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm ((s : ℂ) - τ)
  exact ((hasDerivAt_cauchyAlong continuous_ofReal.aestronglyMeasurable
    (integrable_columnDensity hp t k e he he') (abs_pos.mpr hτ) hd).const_mul
      ((2 * Real.pi * I)⁻¹)).differentiableAt.differentiableWithinAt

theorem columnCauchy_normalization {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g)
    (hzero : ∀ c < p.n - 1, (∫ s in Icc (0 : ℝ) 1,
      columnDensity p t k e s * (s : ℂ) ^ c) = 0) :
    Tendsto (fun τ => columnCauchy p t k e τ * τ ^ p.n) (cobounded ℂ)
      (𝓝 (-(∫ s in Icc (0 : ℝ) 1, columnDensity p t k e s * (s : ℂ) ^ (p.n - 1)) /
        (2 * Real.pi * I))) := by
  have hsource : ∀ᵐ (s : ℝ) ∂(volume.restrict (Icc (0 : ℝ) 1)), ‖(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simpa only [norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
  have hl := tendsto_pow_mul_cauchyAlong continuous_ofReal.aestronglyMeasurable
    (integrable_columnDensity hp t k e he he') hsource (p.n - 1) hzero
  have hn : p.n - 1 + 1 = p.n := Nat.sub_add_cancel hp.1
  rw [hn] at hl
  have hh := hl.const_mul ((2 * Real.pi * I)⁻¹)
  convert hh using 1
  · funext τ
    unfold columnCauchy
    ring
  · rw [div_eq_mul_inv]
    ring

#print axioms differentiableOn_columnCauchy
#print axioms columnCauchy_normalization

end CatalanCore.Uniform.Decay.Machine.RH.Beta
