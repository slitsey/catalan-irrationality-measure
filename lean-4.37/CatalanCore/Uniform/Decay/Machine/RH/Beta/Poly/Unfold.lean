module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det
public import CatalanMeasure.Parametric.RealIntegral
public import CatalanMeasure.Parametric.RealSheet
public import OAI.NumberTheory.Catalan.Estimates.RealCoordinateProduct

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set Filter CatalanMeasure.Parametric OAI.InternalCatalan

/-- The two reciprocal coordinates have the same image. -/
theorem poly_tt_inv (z : ℝ) (hz : z ≠ 0) : tt z⁻¹ = tt z := by
  unfold tt
  field_simp
  <;> ring

/-- Inversion preserves the coordinate Jacobian measure. -/
theorem coordinate_jacobian_inv (z : ℝ) (hz : z ≠ 0) :
    (4 * |z⁻¹| / (1 + (z⁻¹) ^ 2) ^ 2) / z ^ 2 = 4 * |z| / (1 + z ^ 2) ^ 2 := by
  rw [abs_inv, inv_pow, ← sq_abs z]
  have ha : |z| ≠ 0 := abs_ne_zero.mpr hz
  field_simp
  <;> ring

/-- Inversion exchanges the two Laurent monomials of a row. -/
theorem integrand_inv (p : Tuple) (r c : ℕ) (z : ℝ) (hz : z ≠ 0) :
    integrand p r c z⁻¹ / z ^ 2 =
      z ^ (-((r : ℤ) - p.g)) *
        ((1 - tt z) ^ p.h * tt z ^ (p.C - 1) * (4 * |z| / (1 + z ^ 2) ^ 2)) *
          ∫ s in (0 : ℝ)..1, s ^ (p.b + c) * (1 - s) ^ p.q / (1 - tt z * s) := by
  unfold integrand
  rw [poly_tt_inv z hz]
  have hp : (z⁻¹) ^ ((r : ℤ) - p.g) = z ^ (-((r : ℤ) - p.g)) := by simp [zpow_neg]
  rw [hp]
  have hh := coordinate_jacobian_inv z hz
  calc
    _ = z ^ (-((r : ℤ) - p.g)) *
        ((1 - tt z) ^ p.h * tt z ^ (p.C - 1) *
          ((4 * |z⁻¹| / (1 + (z⁻¹) ^ 2) ^ 2) / z ^ 2)) *
          (∫ s in (0 : ℝ)..1, s ^ (p.b + c) * (1 - s) ^ p.q / (1 - tt z * s)) := by ring
    _ = _ := by rw [hh]

/-- The existing real entry formula in the inner sheet coordinate. -/
theorem realEntry_coordinate {P : Parameters} (hP : Admissible P) {j r : ℕ}
    (hj : 0 < j) (hr : r < P.n j) (c : ℕ) :
    realEntry P j r c = ∫ x in Ioo (-1 : ℝ) 1,
      (4 * |x| / (1 + x ^ 2) ^ 2) *
        ((1 - tt x) ^ P.h j * tt x ^ (P.C j - 1) *
          (if x < 0 then (1 / 2 : ℝ) * x ^ (-rowOffset P j r) + (1 / 2 : ℝ) * x ^ rowOffset P j r
            else -(1 / 4 : ℝ) * x ^ (-rowOffset P j r) + (5 / 4 : ℝ) * x ^ rowOffset P j r)) *
        ∫ s in (0 : ℝ)..1, s ^ (P.b j + c) * (1 - s) ^ P.q j / (1 - tt x * s) := by
  rw [realEntry_eq_realPlace_integral, integral_realPlace_eq_coordinate, integral_realCoordinateMeasure]
  apply integral_congr_ae
  have hne : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hne] with x hx hx0
  have ht : realCoordinateInv x = tt x := rfl
  have hfactor : (∫ s in (0 : ℝ)..1,
      realRowAmplitude P j r (realCoordinateInv x) * (CatalanMeasure.Parametric.filteredColumn P j c).eval s /
        (1 - realCoordinateInv x * s)) =
      realRowAmplitude P j r (realCoordinateInv x) *
        (∫ s in (0 : ℝ)..1, (CatalanMeasure.Parametric.filteredColumn P j c).eval s / (1 - realCoordinateInv x * s)) := by
    simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul]
  rw [hfactor, realRowAmplitude_sheet hP hj hr hx hx0]
  simp only [ht, CatalanMeasure.Parametric.filteredColumn, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one]
  ring

end CatalanCore.Uniform.Decay.Machine.RH.Beta



