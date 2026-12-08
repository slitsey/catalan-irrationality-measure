module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Real

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

theorem ratio_deck (ξ η x : ℝ) (hη : 0 < η) {w : ℂ} (hw : w ≠ 0)
    (hn : w ≠ (Primitive.w ξ η x : ℂ)) (hd : w ≠ -(Primitive.w ξ η x : ℂ)⁻¹) :
    ratio ξ η x (CoverAux.deck w) = -(Primitive.w ξ η x : ℂ) ^ 2 / ratio ξ η x w := by
  let a := (Primitive.w ξ η x : ℂ)
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Primitive.w_positive ξ η x hη))
  have hnum : w - a ≠ 0 := sub_ne_zero.mpr hn
  have hden : w + a⁻¹ ≠ 0 := fun h => hd (eq_neg_of_add_eq_zero_left h)
  have hdd : -w⁻¹ + a⁻¹ ≠ 0 := by
    have hh : -w⁻¹ + a⁻¹ = (w - a) / (w * a) := by field_simp [hw, ha] <;> ring
    rw [hh]
    exact div_ne_zero hnum (mul_ne_zero hw ha)
  change (-w⁻¹ - a) / (-w⁻¹ + a⁻¹) = -a ^ 2 / ((w - a) / (w + a⁻¹))
  rw [div_div_eq_mul_div]
  apply (div_eq_div_iff hdd hnum).mpr
  field_simp [hw, ha]
  <;> ring

theorem log_ratio_deck_real_re (ξ η x t : ℝ) (hη : 0 < η) (ht : t ≠ x) :
    (Complex.log (ratio ξ η x (CoverAux.deck (Primitive.w ξ η t : ℂ)))).re =
      2 * Real.log (Primitive.w ξ η x) - Primitive.ell ξ η x t := by
  have ha : 0 < Primitive.w ξ η x := Primitive.w_positive ξ η x hη
  have hw : 0 < Primitive.w ξ η t := Primitive.w_positive ξ η t hη
  have hn : (Primitive.w ξ η t : ℂ) ≠ (Primitive.w ξ η x : ℂ) := by
    intro h
    exact ht (Primitive.w_injective ξ η hη (Complex.ofReal_inj.mp h))
  have hd : (Primitive.w ξ η t : ℂ) ≠ -(Primitive.w ξ η x : ℂ)⁻¹ := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.ofReal_re, ← Complex.ofReal_inv, Complex.neg_re] at hr
    have hi : 0 < (Primitive.w ξ η x)⁻¹ := inv_pos.mpr ha
    linarith
  have hr : ratio ξ η x (Primitive.w ξ η t : ℂ) ≠ 0 := by
    rw [ratio]
    apply div_ne_zero (sub_ne_zero.mpr hn)
    intro h
    exact hd (eq_neg_of_add_eq_zero_left h)
  rw [ratio_deck ξ η x hη (Complex.ofReal_ne_zero.mpr hw.ne') hn hd,
    Complex.log_re, norm_div, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha, Real.log_div (pow_ne_zero 2 ha.ne') (norm_ne_zero_iff.mpr hr), Real.log_pow]
  rw [← Complex.log_re, log_ratio_real_re]
  norm_num

private theorem weighted_deck_re (ξ η t : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    ((charges.map fun q => (q.2 : ℂ) *
      (CoverAux.projection ξ η (CoverAux.deck (Primitive.w ξ η t : ℂ)) - (q.1 : ℂ)) *
      Complex.log (ratio ξ η q.1 (CoverAux.deck (Primitive.w ξ η t : ℂ)))).sum).re =
      2 * ((t : ℝ) * Primitive.logarithmicMoment ξ η charges - Primitive.L ξ η charges) -
      (charges.map fun q => q.2 * Primitive.term ξ η q.1 t).sum := by
  induction charges with
  | nil => simp [Primitive.logarithmicMoment, Primitive.L]
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Complex.add_re]
    rw [ih]
    simp only [CoverAux.projection_deck, projection_real_coordinate ξ η t hη,
      ← Complex.ofReal_sub, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, zero_add, add_zero]
    by_cases ht : t = q.1
    · subst t
      simp only [sub_self, mul_zero, zero_mul, Primitive.term]
      simp only [Primitive.logarithmicMoment, Primitive.L, List.map_cons, List.sum_cons]
      ring
    · rw [log_ratio_deck_real_re ξ η q.1 t hη ht]
      simp only [Primitive.logarithmicMoment, Primitive.L, List.map_cons, List.sum_cons, Primitive.term]
      ring

/-- The negative real coordinate has the opposite real primitive trace. -/
theorem potential_deck_real_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η)
    (hlog : Primitive.logarithmicMoment ξ η charges = 0) :
    (potential ξ η charges (CoverAux.deck (Primitive.w ξ η t : ℂ))).re =
      -Primitive.U ξ η charges t := by
  unfold potential
  rw [Complex.add_re, Complex.add_re, weighted_deck_re ξ η t charges hη, constant_re,
    CoverAux.projection_deck, projection_real_coordinate ξ η t hη, hlog]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add]
  unfold Primitive.U
  ring

#print axioms potential_deck_real_re

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


