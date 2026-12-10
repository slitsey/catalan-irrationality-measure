module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Defs

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory

noncomputable def rationalDensity (m h C : ℕ) (z : ℝ) : ℝ :=
  |z| * z ^ m * (z - 1) ^ (2 * h) / (1 + z ^ 2) ^ (C + h + 1)

theorem abs_sub_one_pow_le (z : ℝ) (h : ℕ) :
    |z - 1| ^ (2 * h) ≤ (2 : ℝ) ^ h * (1 + z ^ 2) ^ h := by
  calc
    |z - 1| ^ (2 * h) = ((z - 1) ^ 2) ^ h := by rw [pow_mul, sq_abs]
    _ ≤ (2 * (1 + z ^ 2)) ^ h := by
      apply pow_le_pow_left₀ (sq_nonneg _)
      nlinarith [sq_nonneg (z + 1)]
    _ = _ := mul_pow _ _ _

theorem abs_rationalDensity_le {m h C : ℕ} (hm : m + 1 ≤ 2 * C) (z : ℝ) :
    |rationalDensity m h C z| ≤ (2 : ℝ) ^ h * (1 + z ^ 2)⁻¹ := by
  have hx : 0 < 1 + z ^ 2 := by positivity
  have hx1 : 1 ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg z]
  have hzpow : |z| ^ (m + 1) ≤ (1 + z ^ 2) ^ C := by
    by_cases hz : |z| ≤ 1
    · exact (pow_le_one₀ (abs_nonneg z) hz).trans (one_le_pow₀ hx1)
    · have hz1 : 1 ≤ |z| := le_of_lt (lt_of_not_ge hz)
      calc
        |z| ^ (m + 1) ≤ |z| ^ (2 * C) := pow_le_pow_right₀ hz1 hm
        _ = (z ^ 2) ^ C := by rw [pow_mul, sq_abs]
        _ ≤ (1 + z ^ 2) ^ C := pow_le_pow_left₀ (sq_nonneg z) (by linarith) C
  have hspow : |z - 1| ^ (2 * h) ≤ (2 : ℝ) ^ h * (1 + z ^ 2) ^ h := by
    exact abs_sub_one_pow_le z h
  calc
    |rationalDensity m h C z| =
        (|z| ^ (m + 1) * |z - 1| ^ (2 * h)) / (1 + z ^ 2) ^ (C + h + 1) := by
      simp only [rationalDensity, abs_div, abs_mul, abs_abs, abs_pow, abs_of_pos hx]
      rw [pow_succ]
      ring
    _ ≤ ((1 + z ^ 2) ^ C * ((2 : ℝ) ^ h * (1 + z ^ 2) ^ h)) /
        (1 + z ^ 2) ^ (C + h + 1) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hzpow hspow (by positivity) (by positivity)) (by positivity)
    _ = (2 : ℝ) ^ h * (1 + z ^ 2)⁻¹ := by
      simp only [pow_add, pow_one]
      field_simp

theorem integrable_rationalDensity {m h C : ℕ} (hm : m + 1 ≤ 2 * C) :
    Integrable (rationalDensity m h C) := by
  have hc : Continuous (rationalDensity m h C) := by
    unfold rationalDensity
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro z
    exact pow_ne_zero _ (ne_of_gt (by positivity : 0 < 1 + z ^ 2))
  apply (integrable_inv_one_add_sq.const_mul ((2 : ℝ) ^ h)).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using abs_rationalDensity_le hm z

#print axioms integrable_rationalDensity

end CatalanCore.Uniform.Decay.Machine.RH.Beta
