module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.RealInversion
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Cauchy

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter

theorem inv_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : (z⁻¹).im ≠ 0 := by
  have hzi : z ≠ 0 := by intro he; apply hz; simp [he]
  rw [Complex.inv_im]
  exact div_ne_zero (neg_ne_zero.mpr hz) (Complex.normSq_pos.mpr hzi).ne'

theorem cauchy_inversion {F : ℝ → ℂ} (hF : Integrable F) {z : ℂ} (hz : z.im ≠ 0) :
    cauchy F z = -z⁻¹ * ((∫ x : ℝ, invertedMass F x) + z⁻¹ * cauchy (invertedMass F) z⁻¹) := by
  have hG := (integrable_real_inversion_iff F).mp hF
  have hinv := inv_im_ne_zero hz
  have hK := integrable_cauchy hG hinv
  have hz0 : z ≠ 0 := by intro he; apply hz; simp [he]
  calc
    cauchy F z = ∫ x : ℝ, invertedMass F x * (((x⁻¹ : ℝ) : ℂ) - z)⁻¹ := by
      rw [cauchy, integral_real_inversion]
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        dsimp only [invertedMass]
        exact (smul_mul_assoc _ _ _).symm)
    _ = ∫ x : ℝ, -z⁻¹ * invertedMass F x - z⁻¹ ^ 2 *
        (invertedMass F x * ((x : ℂ) - z⁻¹)⁻¹) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with x hx
      have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
      have h₁ := real_sub_ne_zero hz x⁻¹
      have h₂ := real_sub_ne_zero hinv x
      simp only [Complex.ofReal_inv] at h₁ ⊢
      have hd : 1 - (x : ℂ) * z ≠ 0 := by
        intro heq
        apply h₁
        field_simp [hx0]
        linear_combination heq
      have hd' : -1 + (x : ℂ) * z ≠ 0 := by
        rw [show -1 + (x : ℂ) * z = -(1 - (x : ℂ) * z) by ring]
        exact neg_ne_zero.mpr hd
      have hc : (-1 + (x : ℂ) * z) * (-1 + (x : ℂ) * z)⁻¹ = 1 := mul_inv_cancel₀ hd'
      field_simp [hx0, hz0, h₁, h₂, hd, hd']
      <;> linear_combination -(invertedMass F x) * hc
    _ = -z⁻¹ * (∫ x : ℝ, invertedMass F x) - z⁻¹ ^ 2 * cauchy (invertedMass F) z⁻¹ := by
      rw [integral_sub (hG.const_mul _) (hK.const_mul _), integral_const_mul, integral_const_mul]
      rfl
    _ = _ := by ring

#print axioms cauchy_inversion

end CatalanCore.Uniform.Decay.Machine.RH.Beta
