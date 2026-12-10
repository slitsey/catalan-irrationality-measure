module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneNorm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem oneModel_bounded_near_one :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ κ : ℂ, ‖κ‖ = 1 → ‖oneModel κ z‖ ≤ 4 := by
  have ht := (Beta.tendsto_sq_endpoint (by norm_num : (1 : ℂ) ^ 2 = 1)).norm
  have hh : ∀ᶠ z in 𝓝 (1 : ℂ), ‖Beta.sq z‖ < 1 :=
    ht.eventually (Iio_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < (1 : ℝ)))
  filter_upwards [hh] with z hz κ hκ
  exact (oneModel_norm_le hκ z).trans (by rw [max_eq_left hz.le]; norm_num)

theorem oneModel_inverse_subpole_bound {κ : ℂ} (hκ : ‖κ‖ = 1) {z : ℂ} (him : z.im ≠ 0) :
    ‖(z - 1) • (oneModel κ z)⁻¹‖ ≤
      4 * (‖z - 1‖ + (1 / 2 : ℝ) * ‖(z - 1) / Beta.sq z‖) := by
  rw [norm_smul]
  have hb := oneModel_inverse_norm_le hκ him
  have hmax : max (1 : ℝ) ‖(2 * Beta.sq z)⁻¹‖ ≤ 1 + ‖(2 * Beta.sq z)⁻¹‖ :=
    max_le (by linarith [norm_nonneg ((2 * Beta.sq z)⁻¹)]) (by linarith)
  have he : ‖z - 1‖ * ‖(2 * Beta.sq z)⁻¹‖ =
      (1 / 2 : ℝ) * ‖(z - 1) / Beta.sq z‖ := by
    simp only [norm_inv, norm_mul, norm_div]
    norm_num
    ring
  calc
    _ ≤ ‖z - 1‖ * (4 * (1 + ‖(2 * Beta.sq z)⁻¹‖)) :=
      mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hmax (by norm_num))) (norm_nonneg _)
    _ = _ := by rw [mul_add]; nlinarith [he]

theorem oneModel_inverse_subpole :
    ∀ ε > (0 : ℝ), ∀ᶠ z in 𝓝 (1 : ℂ), z.im ≠ 0 →
      ∀ κ : ℂ, ‖κ‖ = 1 → ‖(z - 1) • (oneModel κ z)⁻¹‖ ≤ ε := by
  let L : Filter ℂ := 𝓝 1 ⊓ 𝓟 {z : ℂ | z.im ≠ 0}
  have ht1 : Tendsto (fun z : ℂ => ‖z - 1‖) L (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => ‖z - 1‖) := by fun_prop
    simpa using (hc.tendsto (1 : ℂ)).mono_left (show L ≤ 𝓝 (1 : ℂ) from inf_le_left)
  have ht2 : Tendsto (fun z : ℂ => ‖(z - 1) / Beta.sq z‖) L (𝓝 0) := by
    simpa using Beta.tendsto_sub_one_div_sq.norm
  have ht : Tendsto (fun z : ℂ => 4 * (‖z - 1‖ + (1 / 2 : ℝ) * ‖(z - 1) / Beta.sq z‖)) L (𝓝 0) := by
    simpa using (ht1.add (ht2.const_mul (1 / 2 : ℝ))).const_mul 4
  intro ε hε
  have hh : ∀ᶠ z in L, 4 * (‖z - 1‖ + (1 / 2 : ℝ) * ‖(z - 1) / Beta.sq z‖) < ε :=
    ht.eventually (Iio_mem_nhds hε)
  change ∀ᶠ z in 𝓝 (1 : ℂ) ⊓ 𝓟 {z : ℂ | z.im ≠ 0}, _ at hh
  rw [eventually_inf_principal] at hh
  filter_upwards [hh] with z hz him κ hκ
  exact (oneModel_inverse_subpole_bound hκ him).trans (hz him).le

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
