module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.SourceCauchy
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Filter

theorem branch_im_ne_zero {τ z : ℂ} (hτ : τ.im ≠ 0) (hz : z ≠ 0)
    (heq : z + z⁻¹ = 2 * τ) : z.im ≠ 0 := by
  intro hi
  have hh := congrArg Complex.im heq
  norm_num [Complex.add_im, Complex.inv_im, Complex.mul_im, hi] at hh
  exact hτ (by linarith)

theorem z₁_im_ne_zero {τ : ℂ} (hτ : τ.im ≠ 0) : (z₁ τ).im ≠ 0 := by
  apply branch_im_ne_zero hτ (z₁_ne_zero τ)
  rw [show (z₁ τ)⁻¹ = z₂ τ from inv_eq_of_mul_eq_one_right (z₁_mul_z₂ τ)]
  exact z₁_add_z₂ τ

theorem z₂_im_ne_zero {τ : ℂ} (hτ : τ.im ≠ 0) : (z₂ τ).im ≠ 0 := by
  apply branch_im_ne_zero hτ (z₂_ne_zero τ)
  rw [show (z₂ τ)⁻¹ = z₁ τ from inv_eq_of_mul_eq_one_left (z₁_mul_z₂ τ)]
  rw [add_comm]
  exact z₁_add_z₂ τ

theorem sq_ne_zero_offReal {τ : ℂ} (hτ : τ.im ≠ 0) : sq τ ≠ 0 := by
  intro hs
  have hh := sq_squared τ
  rw [hs, zero_pow (by norm_num)] at hh
  have hf : (τ - 1) * (τ + 1) = 0 := by linear_combination -hh
  rcases mul_eq_zero.mp hf with h | h
  · have he := sub_eq_zero.mp h
    exact hτ (by simp [he])
  · have he : τ = -1 := by linear_combination h
    exact hτ (by simp [he])

theorem tau_kernel_branches {τ : ℂ} (hτ : τ.im ≠ 0) {x : ℝ} (hx : x ≠ 0) :
    ((tau x : ℂ) - τ)⁻¹ =
      (z₂ τ * ((x : ℂ) - z₂ τ)⁻¹ - z₁ τ * ((x : ℂ) - z₁ τ)⁻¹) / sq τ := by
  have h₁ := real_sub_ne_zero (z₁_im_ne_zero hτ) x
  have h₂ := real_sub_ne_zero (z₂_im_ne_zero hτ) x
  have ht := real_sub_ne_zero hτ (tau x)
  have hs := sq_ne_zero_offReal hτ
  have hc : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have hp := sq_squared τ
  have heq : ((tau x : ℂ) - τ) =
      (((x : ℂ) - z₁ τ) * ((x : ℂ) - z₂ τ)) / (2 * (x : ℂ)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hc)).mpr
    simp only [tau, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_inv,
      Complex.ofReal_ofNat, z₁, z₂]
    field_simp [hc]
    linear_combination hp
  rw [heq, inv_div]
  field_simp [h₁, h₂, hs]
  simp only [z₁, z₂]
  ring

theorem rowCauchy_branches {p : Tuple} (hp : p.Adm) (t k : ℂ) (e : ℤ)
    (he : -p.g - 1 ≤ e) (he' : e ≤ (p.n : ℤ) - p.g) {τ : ℂ} (hτ : τ.im ≠ 0) :
    rowCauchy p t k e τ =
      (z₂ τ * cauchy (rowMass p t k e) (z₂ τ) -
        z₁ τ * cauchy (rowMass p t k e) (z₁ τ)) / sq τ := by
  have hm := integrable_rowMass hp t k e he he'
  have h₁ := integrable_cauchy hm (z₁_im_ne_zero hτ)
  have h₂ := integrable_cauchy hm (z₂_im_ne_zero hτ)
  unfold rowCauchy cauchyAlong cauchy
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (h₂.const_mul _) (h₁.const_mul _),
    ← integral_div]
  apply integral_congr_ae
  have hn : ∀ᵐ x : ℝ, x ≠ 0 := volume.ae_ne 0
  filter_upwards [hn] with x hx
  rw [tau_kernel_branches hτ hx]
  ring

#print axioms rowCauchy_branches

end CatalanCore.Uniform.Decay.Machine.RH.Beta
