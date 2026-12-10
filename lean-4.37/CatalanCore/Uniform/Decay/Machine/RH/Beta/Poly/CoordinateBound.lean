module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Det

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Beta

open MeasureTheory Set

/-- The real coordinate lies in the closed unit interval. -/
theorem tt_mem (z : ℝ) : tt z ∈ Icc (-1 : ℝ) 1 := by
  have hd : 0 < 1 + z ^ 2 := by positivity
  unfold tt
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith [sq_nonneg (z + 1)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith [sq_nonneg (z - 1)]

/-- A rational monomial of bounded numerator degree is uniformly bounded. -/
theorem monomial_div_bound (z : ℝ) (a q : ℕ) (hq : q ≤ 2 * a) :
    |z| ^ q / (1 + z ^ 2) ^ a ≤ 1 := by
  have hd : 0 < 1 + z ^ 2 := by positivity
  apply (div_le_one (pow_pos hd a)).mpr
  by_cases hz : |z| ≤ 1
  · have hn : |z| ^ q ≤ 1 := pow_le_one₀ (abs_nonneg _) hz
    exact hn.trans (one_le_pow₀ (by nlinarith [sq_nonneg z]))
  · have hz1 : 1 ≤ |z| := (lt_of_not_ge hz).le
    calc
      |z| ^ q ≤ |z| ^ (2 * a) := pow_le_pow_right₀ hz1 hq
      _ = (z ^ 2) ^ a := by rw [pow_mul, sq_abs]
      _ ≤ (1 + z ^ 2) ^ a := pow_le_pow_left₀ (sq_nonneg _) (by linarith) a

/-- Multiplication by the coordinate power controls both zero and infinity. -/
theorem coordinate_monomial_bound (z : ℝ) (hz : z ≠ 0) (a : ℕ) (e : ℤ)
    (he0 : -(a : ℤ) ≤ e) (he1 : e ≤ a) :
    ‖z ^ e * (tt z) ^ a‖ ≤ (2 : ℝ) ^ a := by
  let q := ((a : ℤ) + e).toNat
  have hqcast : (q : ℤ) = (a : ℤ) + e := Int.toNat_of_nonneg (by omega)
  have hq : q ≤ 2 * a := by omega
  have hp : z ^ e * z ^ a = z ^ q := by
    calc
      z ^ e * z ^ a = z ^ e * z ^ (a : ℤ) := by simp
      _ = z ^ (e + (a : ℤ)) := (zpow_add₀ hz _ _).symm
      _ = z ^ (q : ℤ) := by congr 1; omega
      _ = z ^ q := by simp
  have he : z ^ e * (tt z) ^ a = (2 : ℝ) ^ a * z ^ q / (1 + z ^ 2) ^ a := by
    unfold tt
    rw [div_pow, mul_pow]
    calc
      z ^ e * (2 ^ a * z ^ a / (1 + z ^ 2) ^ a) =
          2 ^ a * (z ^ e * z ^ a) / (1 + z ^ 2) ^ a := by ring
      _ = _ := by rw [hp]
  have hd : 0 < 1 + z ^ 2 := by positivity
  calc
    ‖z ^ e * (tt z) ^ a‖ = (2 : ℝ) ^ a * (|z| ^ q / (1 + z ^ 2) ^ a) := by
      rw [he, Real.norm_eq_abs]
      simp only [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hd]
      ring
    _ ≤ (2 : ℝ) ^ a * 1 := mul_le_mul_of_nonneg_left (monomial_div_bound z a q hq) (by positivity)
    _ = _ := mul_one _

/-- The Jacobian in the real coordinate is integrable on the whole real line. -/
theorem integrable_coordinate_jacobian :
    Integrable (fun z : ℝ => 4 * |z| / (1 + z ^ 2) ^ 2) := by
  apply (integrable_inv_one_add_sq.const_mul (2 : ℝ)).mono' ((by fun_prop : Measurable (fun z : ℝ => 4 * |z| / (1 + z ^ 2) ^ 2)).aestronglyMeasurable)
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hd : 0 < 1 + z ^ 2 := by positivity
  calc
    4 * |z| / (1 + z ^ 2) ^ 2 ≤ (2 * (1 + z ^ 2)) / (1 + z ^ 2) ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [sq_nonneg (|z| - 1), sq_abs z]
    _ = 2 * (1 + z ^ 2)⁻¹ := by field_simp

end CatalanCore.Uniform.Decay.Machine.RH.Beta

