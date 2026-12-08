module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Anchor

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

noncomputable def rightWeight (charges : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (charges.map fun q => if t < q.1 then q.2 else 0).sum

theorem log_ratio_real_im (ξ η x t : ℝ) (hη : 0 < η) :
    (Complex.log (ratio ξ η x (Primitive.w ξ η t : ℂ))).im =
      if t < x then Real.pi else 0 := by
  by_cases ht : t < x
  · simpa only [if_pos ht] using log_ratio_real_im_of_lt ξ η x t hη ht
  · rw [if_neg ht, ratio_real_coordinate, Complex.log_im]
    apply Complex.arg_ofReal_of_nonneg
    exact div_nonneg (sub_nonneg.mpr ((coordinate_strictMono ξ η hη).monotone (le_of_not_gt ht)))
      (add_nonneg (Primitive.w_positive ξ η t hη).le
        (one_div_pos.mpr (Primitive.w_positive ξ η x hη)).le)

/-- The boundary imaginary phase is determined by residues to the right. -/
theorem phase_real_im (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t : ℝ) (hη : 0 < η) :
    (phase ξ η charges (Primitive.w ξ η t : ℂ)).im = Real.pi * (1 + rightWeight charges t) := by
  have hs : ((charges.map fun q => (q.2 : ℂ) *
      Complex.log (ratio ξ η q.1 (Primitive.w ξ η t : ℂ))).sum).im =
      Real.pi * rightWeight charges t := by
    induction charges with
    | nil => simp [rightWeight]
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Complex.add_im]
      rw [ih]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, log_ratio_real_im ξ η q.1 t hη, rightWeight, List.map_cons, List.sum_cons]
      split_ifs <;> ring
  unfold phase
  rw [Complex.add_im, hs]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_one, zero_mul, add_zero]
  ring

/-- Two points in the same charge gap have the same imaginary boundary phase. -/
theorem phase_real_im_eq_of_same_gap (ξ η : ℝ) (charges : List (ℝ × ℝ)) (t u : ℝ)
    (hη : 0 < η) (hgap : ∀ q ∈ charges, t < q.1 ↔ u < q.1) :
    (phase ξ η charges (Primitive.w ξ η t : ℂ)).im =
      (phase ξ η charges (Primitive.w ξ η u : ℂ)).im := by
  rw [phase_real_im ξ η charges t hη, phase_real_im ξ η charges u hη]
  congr 2
  unfold rightWeight
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [hgap q hq]

#print axioms phase_real_im
#print axioms phase_real_im_eq_of_same_gap

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace
