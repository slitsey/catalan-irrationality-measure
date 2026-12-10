module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Ratio

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex

theorem log_ratio_I (ξ η x : ℝ) (hη : 0 < η) :
    Complex.log (ratio ξ η x I) = (Real.log (Primitive.w ξ η x) : ℂ) +
      (Real.pi : ℂ) / 2 * I := by
  rw [ratio_I ξ η x hη, Complex.log_mul_ofReal _ (Primitive.w_positive ξ η x hη)
    I (by norm_num), Complex.log_I]

theorem phase_I_formula (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    phase ξ η charges I = (Primitive.logarithmicMoment ξ η charges : ℂ) +
      (Real.pi : ℂ) * I * (1 + ((charges.map Prod.snd).sum : ℂ) / 2) := by
  have hs : (charges.map fun q => (q.2 : ℂ) * Complex.log (ratio ξ η q.1 I)).sum =
      (Primitive.logarithmicMoment ξ η charges : ℂ) +
      (Real.pi : ℂ) * I / 2 * ((charges.map Prod.snd).sum : ℂ) := by
    induction charges with
    | nil => simp [Primitive.logarithmicMoment]
    | cons q qs ih =>
      simp only [List.map_cons, List.sum_cons, Primitive.logarithmicMoment, log_ratio_I _ _ _ hη] at ih ⊢
      push_cast
      rw [ih]
      ring
  rw [phase, hs]
  ring

theorem phase_I (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hm : Moments ξ η charges) : phase ξ η charges I = 0 := by
  rw [phase_I_formula ξ η charges hη, hm.logarithmic, hm.weight]
  push_cast
  ring

theorem constant_re (ξ η : ℝ) (charges : List (ℝ × ℝ)) :
    (constant ξ η charges).re = Primitive.L ξ η charges := by
  simp [constant, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]

private theorem weighted_tip_sum (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η) :
    (charges.map fun q => (q.2 : ℂ) * (CoverAux.projection ξ η I - (q.1 : ℂ)) *
      Complex.log (ratio ξ η q.1 I)).sum =
      CoverAux.projection ξ η I * (Primitive.logarithmicMoment ξ η charges : ℂ) -
      (Primitive.L ξ η charges : ℂ) + (Real.pi : ℂ) * I / 2 *
      (CoverAux.projection ξ η I * ((charges.map Prod.snd).sum : ℂ) -
        (firstMoment charges : ℂ)) := by
  induction charges with
  | nil => simp [Primitive.logarithmicMoment, Primitive.L, firstMoment]
  | cons q qs ih =>
    simp only [List.map_cons, List.sum_cons, Primitive.logarithmicMoment, Primitive.L,
      firstMoment, log_ratio_I _ _ _ hη] at ih ⊢
    push_cast
    rw [ih]
    ring

/-- Both the real and imaginary additive constants are fixed by the tip marking. -/
theorem potential_I (ξ η : ℝ) (charges : List (ℝ × ℝ)) (hη : 0 < η)
    (hm : Moments ξ η charges) : potential ξ η charges I = 0 := by
  unfold potential
  rw [weighted_tip_sum ξ η charges hη, hm.logarithmic, hm.weight]
  unfold constant
  push_cast
  ring

#print axioms phase_I
#print axioms potential_I

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace


