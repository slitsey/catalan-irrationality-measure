module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneLogs
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneBasicBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Matrix
open scoped Matrix.Norms.Operator

theorem one_log_row_bound {r D K : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hD : 0 ≤ D)
    (hK : 0 ≤ K) {A B R q : ℂ} (hA : ‖A‖ ≤ D * r ^ 2) (hB : ‖B‖ ≤ D * r ^ 2)
    (hR : r * ‖R‖ ≤ K) (hq : ‖q‖ ≤ 2) :
    ‖-A * R / oneLogDen + B * q / 2‖ ≤ (K * ‖oneLogDen‖⁻¹ + 1) * D * r := by
  calc
    _ ≤ ‖A‖ * ‖R‖ / ‖oneLogDen‖ + ‖B‖ * ‖q‖ / 2 := by
      simpa [norm_div, norm_mul] using norm_add_le (-A * R / oneLogDen) (B * q / 2)
    _ ≤ D * r ^ 2 * ‖R‖ / ‖oneLogDen‖ + D * r ^ 2 * 2 / 2 := by gcongr
    _ = D * r * (r * ‖R‖ * ‖oneLogDen‖⁻¹ + r) := by ring
    _ ≤ D * r * (K * ‖oneLogDen‖⁻¹ + 1) := by gcongr
    _ = _ := by ring

theorem one_log_column_bound {r E K : ℝ} (hr0 : 0 ≤ r) (hE : 0 ≤ E) (hK : 0 ≤ K)
    {f L : ℂ} (hf : ‖f‖ ≤ E * r ^ 2) (hL : r * ‖L‖ ≤ K) :
    ‖f * L / oneLogDen‖ ≤ (K * ‖oneLogDen‖⁻¹) * E * r := by
  rw [norm_div, norm_mul]
  calc
    _ ≤ E * r ^ 2 * ‖L‖ / ‖oneLogDen‖ := by gcongr
    _ = E * r * (r * ‖L‖) * ‖oneLogDen‖⁻¹ := by ring
    _ ≤ E * r * K * ‖oneLogDen‖⁻¹ := by gcongr
    _ = _ := by ring

theorem one_log_iterated_bound {r D E K : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) {f A B L s : ℂ}
    (hf : ‖f‖ ≤ E * r ^ 2) (hA : ‖A‖ ≤ D * r ^ 2) (hB : ‖B‖ ≤ D * r ^ 2)
    (hL : r * ‖L‖ ≤ K) (hs : ‖s‖ ≤ 2) :
    ‖-f * A * L ^ 2 / (2 * oneLogDen ^ 2) + f * B * s / 4‖ ≤
      (K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + 1) * D * E * r := by
  have hr2 : r ^ 2 ≤ r := by nlinarith
  have hr4 : r ^ 4 ≤ r := by
    calc
      r ^ 4 = r ^ 2 * r ^ 2 := by ring
      _ ≤ r * r := mul_le_mul hr2 hr2 (sq_nonneg _) hr0
      _ = r ^ 2 := by ring
      _ ≤ r := hr2
  calc
    _ ≤ ‖f‖ * ‖A‖ * ‖L‖ ^ 2 / ‖2 * oneLogDen ^ 2‖ + ‖f‖ * ‖B‖ * ‖s‖ / 4 := by
      have hn1 : ‖-f * A * L ^ 2 / (2 * oneLogDen ^ 2)‖ =
          ‖f‖ * ‖A‖ * ‖L‖ ^ 2 / ‖2 * oneLogDen ^ 2‖ := by
        rw [norm_div, norm_mul, norm_mul, norm_neg, norm_pow]
      have hn2 : ‖f * B * s / 4‖ = ‖f‖ * ‖B‖ * ‖s‖ / 4 := by
        rw [norm_div, norm_mul, norm_mul] <;> norm_num
      exact (norm_add_le (-f * A * L ^ 2 / (2 * oneLogDen ^ 2)) (f * B * s / 4)).trans (by rw [hn1, hn2])
    _ ≤ (E * r ^ 2) * (D * r ^ 2) * ‖L‖ ^ 2 / ‖2 * oneLogDen ^ 2‖ +
        (E * r ^ 2) * (D * r ^ 2) * 2 / 4 := by gcongr
    _ = D * E * r ^ 2 * (r * ‖L‖) ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + D * E * r ^ 4 / 2 := by ring
    _ ≤ D * E * r ^ 2 * K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + D * E * r ^ 4 / 2 := by gcongr
    _ ≤ D * E * r * K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + D * E * r := by
      apply add_le_add
      · gcongr
      · have hh : r ^ 4 / 2 ≤ r := by linarith
        nlinarith [mul_nonneg hD hE]
    _ = _ := by ring

noncomputable def oneLogMajorant (K D E : ℝ) : ℝ :=
  (K * ‖oneLogDen‖⁻¹ + 1) * D + (K * ‖oneLogDen‖⁻¹) * E +
    (K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + 1) * D * E

noncomputable def oneLogError (K D E : ℝ) : ℝ :=
  4 * (5 * oneLogMajorant K D E + 2 * oneLogMajorant K D E ^ 2)

/-- Dividing the full frame and inverse errors by distance costs only two vanishing powers. -/
theorem oneLogFrame_weighted_bounds {r D E K : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K) {A B C F f L R s q : ℂ}
    (hA : ‖A‖ ≤ D * r ^ 2) (hB : ‖B‖ ≤ D * r ^ 2)
    (hC : ‖C‖ ≤ D * r ^ 2) (hF : ‖F‖ ≤ D * r ^ 2) (hf : ‖f‖ ≤ E * r ^ 2)
    (hL : r * ‖L‖ ≤ K) (hR : r * ‖R‖ ≤ K) (hs : ‖s‖ ≤ 2) (hq : ‖q‖ ≤ 2) :
    ‖oneLogFrame A B C F f L R s q - 1‖ ≤ oneLogError K D E * r ∧
      ‖(oneLogFrame A B C F f L R s q)⁻¹ - 1‖ ≤ oneLogError K D E * r := by
  let S := oneLogMajorant K D E
  have hS : 0 ≤ S := by dsimp [S, oneLogMajorant]; positivity
  have h1 := one_log_row_bound hr0 hr1 hD hK hA hB hR hq
  have h2 := one_log_row_bound hr0 hr1 hD hK hC hF hR hq
  have h3 := one_log_column_bound hr0 hE hK hf hL
  have h4 := one_log_iterated_bound hr0 hr1 hD hE hK hf hA hB hL hs
  have h5 := one_log_iterated_bound hr0 hr1 hD hE hK hf hC hF hL hs
  let U := (K * ‖oneLogDen‖⁻¹ + 1) * D
  let V := (K * ‖oneLogDen‖⁻¹) * E
  let W := (K ^ 2 * ‖2 * oneLogDen ^ 2‖⁻¹ + 1) * D * E
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hSeq : S = U + V + W := rfl
  have hSU : U ≤ S := by rw [hSeq]; linarith
  have hSV : V ≤ S := by rw [hSeq]; linarith
  have hSW : W ≤ S := by rw [hSeq]; linarith
  have hb1 : ‖-A * R / oneLogDen + B * q / 2‖ ≤ S * r := h1.trans (mul_le_mul_of_nonneg_right hSU hr0)
  have hb2 : ‖-C * R / oneLogDen + F * q / 2‖ ≤ S * r := h2.trans (mul_le_mul_of_nonneg_right hSU hr0)
  have hb3 : ‖f * L / oneLogDen‖ ≤ S * r := h3.trans (mul_le_mul_of_nonneg_right hSV hr0)
  have hb4 : ‖-f * A * L ^ 2 / (2 * oneLogDen ^ 2) + f * B * s / 4‖ ≤ S * r := h4.trans (mul_le_mul_of_nonneg_right hSW hr0)
  have hb5 : ‖-f * C * L ^ 2 / (2 * oneLogDen ^ 2) + f * F * s / 4‖ ≤ S * r := h5.trans (mul_le_mul_of_nonneg_right hSW hr0)
  have hac : ‖-A * R / oneLogDen + B * q / 2‖ * ‖f * L / oneLogDen‖ ≤ S ^ 2 * r := by
    calc
      _ ≤ (S * r) * (S * r) := mul_le_mul hb1 hb3 (norm_nonneg _) (mul_nonneg hS hr0)
      _ = S ^ 2 * r ^ 2 := by ring
      _ ≤ S ^ 2 * r := mul_le_mul_of_nonneg_left (by nlinarith : r ^ 2 ≤ r) (sq_nonneg S)
  have hbc : ‖-C * R / oneLogDen + F * q / 2‖ * ‖f * L / oneLogDen‖ ≤ S ^ 2 * r := by
    calc
      _ ≤ (S * r) * (S * r) := mul_le_mul hb2 hb3 (norm_nonneg _) (mul_nonneg hS hr0)
      _ = S ^ 2 * r ^ 2 := by ring
      _ ≤ S ^ 2 * r := mul_le_mul_of_nonneg_left (by nlinarith : r ^ 2 ≤ r) (sq_nonneg S)
  constructor
  · have hb := triangular_sub_one_norm_le (-A * R / oneLogDen + B * q / 2)
      (-C * R / oneLogDen + F * q / 2) (f * L / oneLogDen)
      (-f * A * L ^ 2 / (2 * oneLogDen ^ 2) + f * B * s / 4)
      (-f * C * L ^ 2 / (2 * oneLogDen ^ 2) + f * F * s / 4)
    change _ ≤ 4 * (5 * S + 2 * S ^ 2) * r
    change ‖oneLogFrame A B C F f L R s q - 1‖ ≤ _ at hb
    nlinarith [mul_nonneg (sq_nonneg S) hr0]
  · have hb := triangular_inverse_sub_one_norm_le (-A * R / oneLogDen + B * q / 2)
      (-C * R / oneLogDen + F * q / 2) (f * L / oneLogDen)
      (-f * A * L ^ 2 / (2 * oneLogDen ^ 2) + f * B * s / 4)
      (-f * C * L ^ 2 / (2 * oneLogDen ^ 2) + f * F * s / 4)
    change _ ≤ 4 * (5 * S + 2 * S ^ 2) * r
    change ‖(oneLogFrame A B C F f L R s q)⁻¹ - 1‖ ≤ _ at hb
    nlinarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
