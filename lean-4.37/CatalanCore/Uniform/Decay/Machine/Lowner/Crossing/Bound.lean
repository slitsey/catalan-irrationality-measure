module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Crossing.Weight

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open MeasureTheory Filter Topology Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Jet

/-- Cubic crossing clearance gives only polynomial loss in the periodic source, uniformly in a cone. -/
theorem periodicSource_cone_bound (D : ClassDRationalDesign) {B x₀ : ℝ} (hB : 0 ≤ B)
    (hclear : ∀ᶠ n : ℕ in atTop, ∀ j : Fin D.poleCount, ∀ k : ℤ,
      (n : ℝ)⁻¹ ^ 3 ≤ |x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n|) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      |z.re - x₀| ≤ B * |z.im| →
      ‖D.periodicSource ((n : ℂ) * z)‖ ≤
        C * (n : ℝ) ^ K * Real.exp (-(2 * Real.pi * n * |z.im|)) := by
  let c := CrossingAux.coneSineConstant B
  have hc : 0 < c := CrossingAux.coneSineConstant_pos hB
  obtain ⟨C, hC, K, hpoly⟩ := CrossingAux.sourceBound_scaled D hc
  refine ⟨C, hC, K, ?_⟩
  filter_upwards [hclear, eventually_ge_atTop 1] with n hn hn1 z hz
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hδ : 0 < (n : ℝ)⁻¹ ^ 2 := by positivity
  have hδ1 : (n : ℝ)⁻¹ ^ 2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hnR)
  have hgap (j : Fin D.poleCount) (k : ℤ) :
      (n : ℝ)⁻¹ ^ 2 ≤ |(n : ℝ) * x₀ + ((D.pole j).offset : ℝ) - k| := by
    have h := mul_le_mul_of_nonneg_left (hn j k) hn0.le
    have he0 : (n : ℝ) * x₀ + ((D.pole j).offset : ℝ) - k =
        (n : ℝ) * (x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n) := by
      field_simp <;> ring
    have he : |(n : ℝ) * x₀ + ((D.pole j).offset : ℝ) - k| =
        (n : ℝ) * |x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n| := by
      rw [he0, abs_mul, abs_of_nonneg hn0.le]
    rw [he]
    have hi : (n : ℝ)⁻¹ ^ 2 = (n : ℝ) * (n : ℝ)⁻¹ ^ 3 := by field_simp
    rw [hi]
    exact h
  have hcone : |((n : ℂ) * z).re - (n : ℝ) * x₀| ≤ B * |((n : ℂ) * z).im| := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, mul_zero, sub_zero, add_zero]
    rw [← mul_sub, abs_mul, abs_of_nonneg hn0.le, abs_mul, abs_of_nonneg hn0.le]
    nlinarith [mul_le_mul_of_nonneg_left hz hn0.le]
  have hsin (j : Fin D.poleCount) : (c / (n : ℝ) ^ 2) * Real.exp (Real.pi * |((n : ℂ) * z).im|) ≤
      ‖Complex.sin ((Real.pi : ℂ) * ((n : ℂ) * z + (((D.pole j).offset : ℝ) : ℂ)))‖ := by
    have h := CrossingAux.sine_guard_cone hB hδ hδ1 (hgap j) hcone
    simpa only [div_eq_mul_inv, inv_pow] using h
  have hsource := D.norm_periodicSource_le (κ := c / (n : ℝ) ^ 2) (by positivity) hsin
  have hscaled : |((n : ℂ) * z).im| = (n : ℝ) * |z.im| := by
    simp [Complex.mul_im, abs_mul, abs_of_nonneg hn0.le]
  have hb := (mul_le_mul_of_nonneg_right (hpoly n hnR)
    (Real.exp_pos (-(2 * Real.pi * |((n : ℂ) * z).im|))).le)
  exact hsource.trans (by simpa only [hscaled, mul_assoc] using hb)

/-- The scaled carrier weight against normalized arc length has one additional power of n. -/
theorem periodicWeight_cone_bound (D : ClassDRationalDesign) {B x₀ : ℝ} (hB : 0 ≤ B)
    (hclear : ∀ᶠ n : ℕ in atTop, ∀ j : Fin D.poleCount, ∀ k : ℤ,
      (n : ℝ)⁻¹ ^ 3 ≤ |x₀ - ((k : ℝ) - ((D.pole j).offset : ℝ)) / n|) :
    ∃ C > (0 : ℝ), ∃ K : ℕ, ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      |z.re - x₀| ≤ B * |z.im| →
      ‖(n : ℂ) * (2 * Real.pi * Complex.I)⁻¹ * D.periodicSource ((n : ℂ) * z)‖ ≤
        C * (n : ℝ) ^ K * Real.exp (-(2 * Real.pi * n * |z.im|)) := by
  obtain ⟨C, hC, K, h⟩ := periodicSource_cone_bound D hB hclear
  let q : ℝ := ‖((2 * Real.pi * Complex.I : ℂ)⁻¹)‖
  have hq : 0 ≤ q := norm_nonneg _
  refine ⟨(q + 1) * C, by positivity, K + 1, ?_⟩
  filter_upwards [h] with n hn z hz
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  calc
    _ ≤ ((n : ℝ) * q) * (C * (n : ℝ) ^ K * Real.exp (-(2 * Real.pi * n * |z.im|))) :=
      mul_le_mul_of_nonneg_left (hn z hz) (by positivity)
    _ ≤ _ := by
      rw [pow_succ]
      nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg (Nat.cast_nonneg n) K))
        (mul_nonneg hC.le (Real.exp_pos (-(2 * Real.pi * n * |z.im|))).le)]

#print axioms periodicSource_cone_bound
#print axioms periodicWeight_cone_bound

end CatalanCore.Uniform.Decay.Machine.Lowner
