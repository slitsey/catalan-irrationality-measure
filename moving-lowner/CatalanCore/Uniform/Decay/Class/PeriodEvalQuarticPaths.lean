module

public import CatalanCore.Uniform.Decay.Class.PeriodEvalLaurentMoments
public import Mathlib.Analysis.Complex.SqrtDeriv

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign.PeriodEval

noncomputable def quarticRoots (a b c d z : ℂ) : ℂ := (z-a)*(z-b)*(z-c)*(z-d)

noncomputable def chordPoint (a b : ℂ) (t : ℝ) : ℂ := a+(b-a)*(t : ℂ)

noncomputable def chordQuarticLift (a b c d : ℂ) (t : ℝ) : ℂ :=
  let z := chordPoint a b t
  Complex.I*(b-a)*(Real.sqrt (t*(1-t)) : ℂ)*(z-c).sqrt*(z-d).sqrt

theorem principalSqrt_square (z : ℂ) : z.sqrt^2 = z := by
  unfold Complex.sqrt
  rw [← Complex.cpow_nat_mul]
  norm_num

theorem chordQuarticLift_square (a b c d : ℂ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    chordQuarticLift a b c d t ^2 = quarticRoots a b c d (chordPoint a b t) := by
  have hnonneg : 0 ≤ t*(1-t) := mul_nonneg h₀ (sub_nonneg.mpr h₁)
  have hs : ((Real.sqrt (t*(1-t)) : ℝ) : ℂ)^2 = (t : ℂ)*(1-(t : ℂ)) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hnonneg]
    push_cast
    rfl
  unfold chordQuarticLift quarticRoots chordPoint
  simp only [mul_pow, Complex.I_sq, hs, principalSqrt_square]
  ring

theorem chordQuartic_parameter_integrand (a b c d : ℂ) (num : ℂ → ℂ) (hab : a ≠ b)
    {t : ℝ} (h₀ : 0 < t) (h₁ : t < 1) :
    (b-a)*num (chordPoint a b t) / chordQuarticLift a b c d t =
      betaLegWeight (1/2) (1/2) t *
        (-Complex.I*num (chordPoint a b t) /
          ((chordPoint a b t-c).sqrt*(chordPoint a b t-d).sqrt)) := by
  rw [betaHalfHalf_weight h₀.le h₁.le]
  unfold chordQuarticLift
  have hδ : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  simp only [Complex.ofReal_inv, div_eq_mul_inv, mul_inv_rev]
  rw [Complex.inv_I]
  calc
    _ = (-Complex.I) * ((b-a)*(b-a)⁻¹) * ((Real.sqrt (t*(1-t)) : ℝ) : ℂ)⁻¹ *
      num (chordPoint a b t) * ((chordPoint a b t-c).sqrt)⁻¹ *
      ((chordPoint a b t-d).sqrt)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ hδ]; ring

noncomputable def rayPoint (b direction : ℂ) (t : ℝ) : ℂ :=
  b + direction*(t : ℂ)/(1-(t : ℂ))

noncomputable def rayFactor (b a direction : ℂ) (t : ℝ) : ℂ :=
  (1-(t : ℂ))*(b-a)+direction*(t : ℂ)

noncomputable def rayQuarticLift (a b c d direction : ℂ) (t : ℝ) : ℂ :=
  direction.sqrt*(Real.sqrt t : ℂ)*(rayFactor b a direction t).sqrt*
    (rayFactor b c direction t).sqrt*(rayFactor b d direction t).sqrt/(1-(t : ℂ))^2

theorem rayFactor_identity (b a direction : ℂ) (t : ℝ) (ht : t ≠ 1) :
    rayPoint b direction t-a = rayFactor b a direction t/(1-(t : ℂ)) := by
  have h : (1 : ℂ)-(t : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm ht)
  unfold rayPoint rayFactor
  field_simp [h] <;> ring

theorem rayQuarticLift_square (a b c d direction : ℂ) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) :
    rayQuarticLift a b c d direction t ^2 = quarticRoots a b c d (rayPoint b direction t) := by
  have hs : ((Real.sqrt t : ℝ) : ℂ)^2 = (t : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt h₀]
  unfold rayQuarticLift quarticRoots
  simp only [div_pow, mul_pow, hs, principalSqrt_square, rayFactor_identity _ _ _ _ h₁.ne]
  simp only [rayFactor, sub_self, mul_zero, zero_add]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

end CatalanCore.Uniform.Decay.CurveSign.PeriodEval
