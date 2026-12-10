module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneDensity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

theorem oneScale_norm_le (H N : ℕ) {t z : ℂ} (ht : ‖t‖ = 1) (hz : (1 / 2 : ℝ) ≤ ‖z‖) :
    ‖oneScale H N t z‖ ≤ (Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ H := by
  have hzpos : 0 < ‖z‖ := by linarith
  have hzi : ‖z‖⁻¹ ≤ (2 : ℝ) := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ hzpos).mpr
    linarith
  have he : ‖oneScale H N t z‖ = (Real.pi / 2) * ‖z - 1‖ ^ H * (‖z‖⁻¹) ^ N := by
    simp [oneScale, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, ht, div_eq_mul_inv, inv_pow]
  rw [he]
  calc
    _ ≤ (Real.pi + 1) * ‖z - 1‖ ^ H * (2 : ℝ) ^ N := by gcongr; linarith [Real.pi_pos]
    _ = _ := by ring

theorem oneCoefficients_norm_le {H G N : ℕ} (hH : 1 ≤ H) {t k z : ℂ}
    (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ 1) (hzlo : (1 / 2 : ℝ) ≤ ‖z‖) (hzhi : ‖z‖ ≤ 2)
    (hs : ‖z ^ 2 - 1‖ ≤ 1) (hzp : 1 ≤ ‖z + 1‖) (hr : ‖z - 1‖ ≤ 1) (a : Fin 4) :
    ‖oneCoefficients H G N t k z a‖ ≤
      (2 * (Real.pi + 1) * (2 : ℝ) ^ N * (3 : ℝ) ^ G) * ‖z - 1‖ ^ (H - 1) := by
  have hE := (one_polynomial_bounds G hzhi hs).1
  have hO := (one_polynomial_bounds G hzhi hs).2
  have hp : ‖z - 1‖ ^ H ≤ ‖z - 1‖ ^ (H - 1) := by
    have hn : H = (H - 1) + 1 := by omega
    conv_lhs => rw [hn, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) hr
  have hS := oneScale_norm_le H N ht hzlo
  have hS' := oneScale_norm_le (H - 1) N ht hzlo
  have hkm : ‖k - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show ‖k‖ + 1 ≤ 2 by linarith))
  have hmk : ‖1 - k‖ ≤ 2 := (norm_sub_le _ _).trans (by simpa using (show 1 + ‖k‖ ≤ 2 by linarith))
  have hkp : ‖1 + k‖ ≤ 2 := (norm_add_le _ _).trans (by simpa using (show 1 + ‖k‖ ≤ 2 by linarith))
  fin_cases a
  · change ‖oneScale H N t z * (k - 1) * oneOdd G z‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ H) * 2 * (3 : ℝ) ^ G := by gcongr
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ (H - 1)) * 2 * (3 : ℝ) ^ G := by gcongr
      _ = _ := by ring
  · change ‖oneScale (H - 1) N t z * (1 + k) * oneEven G z / (z + 1)‖ ≤ _
    rw [norm_div]
    calc
      _ ≤ ‖oneScale (H - 1) N t z * (1 + k) * oneEven G z‖ := div_le_self (norm_nonneg _) hzp
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ (H - 1)) * 2 * (3 : ℝ) ^ G := by rw [norm_mul, norm_mul]; gcongr
      _ = _ := by ring
  · change ‖oneScale H N t z * (1 - k) * oneEven G z‖ ≤ _
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ H) * 2 * (3 : ℝ) ^ G := by gcongr
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ (H - 1)) * 2 * (3 : ℝ) ^ G := by gcongr
      _ = _ := by ring
  · change ‖-oneScale H N t z * (1 + k) * oneOdd G z‖ ≤ _
    rw [norm_mul, norm_mul, norm_neg]
    calc
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ H) * 2 * (3 : ℝ) ^ G := by gcongr
      _ ≤ ((Real.pi + 1) * (2 : ℝ) ^ N * ‖z - 1‖ ^ (H - 1)) * 2 * (3 : ℝ) ^ G := by gcongr
      _ = _ := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
