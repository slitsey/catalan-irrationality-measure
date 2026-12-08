module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Real
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

theorem coordinate_strictMono (ξ η : ℝ) (hη : 0 < η) : StrictMono (Primitive.w ξ η) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(Primitive.w_hasDerivAt ξ η t hη).deriv]
  exact div_pos (Primitive.w_positive ξ η t hη) (Primitive.R_positive ξ η t hη)

theorem log_ratio_real_im_of_lt (ξ η x t : ℝ) (hη : 0 < η) (ht : t < x) :
    (Complex.log (ratio ξ η x (Primitive.w ξ η t : ℂ))).im = Real.pi := by
  rw [ratio_real_coordinate, Complex.log_im]
  apply Complex.arg_ofReal_of_neg
  exact div_neg_of_neg_of_pos
    (sub_neg.mpr (coordinate_strictMono ξ η hη ht))
    (add_pos (Primitive.w_positive ξ η t hη)
      (one_div_pos.mpr (Primitive.w_positive ξ η x hη)))

theorem constant_im (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    (constant ξ η charges).im = Real.pi / 2 * firstMoment charges := by
  simp [constant, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem weighted_left_im (ξ η t : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (ht : ∀ q ∈ charges, t < q.1) :
    ((charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η (Primitive.w ξ η t : ℂ) - (q.1 : ℂ)) *
      Complex.log (ratio ξ η q.1 (Primitive.w ξ η t : ℂ))).sum).im =
      Real.pi * (t * (charges.map Prod.snd).sum - firstMoment charges) := by
  induction charges with
  | nil => simp [firstMoment]
  | cons q qs ih =>
    have hq := ht q (by simp)
    have hqs : ∀ c ∈ qs, t < c.1 := fun c hc => ht c (by simp [hc])
    simp only [List.map_cons, List.sum_cons, Complex.add_im]
    rw [ih hqs]
    simp only [projection_real_coordinate ξ η t hη, ← Complex.ofReal_sub,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, zero_add, add_zero,
      log_ratio_real_im_of_lt ξ η q.1 t hη hq, firstMoment, List.map_cons, List.sum_cons]
    ring

/-- The finite positive end is selected by the sign of this explicit height. -/
theorem potential_left_im (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η)
    (hweight : (charges.map Prod.snd).sum = -2) (ht : ∀ q ∈ charges, t < q.1) :
    (potential ξ η charges (Primitive.w ξ η t : ℂ)).im =
      -Real.pi * (t + firstMoment charges / 2) := by
  unfold potential
  rw [Complex.add_im, Complex.add_im, weighted_left_im ξ η t charges hη ht,
    constant_im, projection_real_coordinate ξ η t hη, hweight]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, zero_add, add_zero,
    sub_zero]
  ring

#print axioms potential_left_im

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

