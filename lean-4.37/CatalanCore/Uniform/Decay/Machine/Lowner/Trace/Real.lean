module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Normalization

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

theorem projection_real_coordinate (ξ η t : ℝ) (hη : 0 < η) :
    CoverAux.projection ξ η (Primitive.w ξ η t : ℂ) = (t : ℂ) := by
  unfold CoverAux.projection
  rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Primitive.w_sub_inv ξ η t hη]
  push_cast
  field_simp [ne_of_gt hη]
  <;> ring

theorem ratio_real_coordinate (ξ η x t : ℝ) :
    ratio ξ η x (Primitive.w ξ η t : ℂ) =
      (((Primitive.w ξ η t - Primitive.w ξ η x) /
        (Primitive.w ξ η t + 1 / Primitive.w ξ η x) : ℝ) : ℂ) := by
  simp [ratio, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, div_eq_mul_inv]

theorem log_ratio_real_re (ξ η x t : ℝ) :
    (Complex.log (ratio ξ η x (Primitive.w ξ η t : ℂ))).re = Primitive.ell ξ η x t := by
  rw [ratio_real_coordinate, Complex.log_ofReal_re]
  simp only [Primitive.ell, Real.log_abs]

private theorem weighted_real_re (ξ η t : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    ((charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η (Primitive.w ξ η t : ℂ) - (q.1 : ℂ)) *
      Complex.log (ratio ξ η q.1 (Primitive.w ξ η t : ℂ))).sum).re =
      (charges.map fun q => q.2 * Primitive.term ξ η q.1 t).sum := by
  induction charges with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    rw [ih]
    simp only [projection_real_coordinate ξ η t hη, ← Complex.ofReal_sub]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, zero_add, add_zero, log_ratio_real_re, Primitive.term]
    ring

/-- The explicit potential has exactly the real primitive's normalization,
including at charged points, where the logarithmic product vanishes. -/
theorem potential_real_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    (potential ξ η charges (Primitive.w ξ η t : ℂ)).re = Primitive.U ξ η charges t := by
  unfold potential
  rw [Complex.add_re, Complex.add_re, weighted_real_re ξ η t charges hη, constant_re,
    projection_real_coordinate ξ η t hη]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_sub, one_mul,
    add_zero, zero_add]
  unfold Primitive.U
  ring

#print axioms potential_real_re

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

