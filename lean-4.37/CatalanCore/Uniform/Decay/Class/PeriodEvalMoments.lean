module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

namespace CatalanCore.Uniform.Decay.CurveSign.PeriodEval

open Complex
open scoped Interval BigOperators

/-- Normalized monomial moments of the beta weight, in exact rational arithmetic. -/
def betaMomentRatio (a b : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => betaMomentRatio a b k * (a + k) / (a + b + k)

private theorem betaIntegral_succ_left {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    betaIntegral (a + 1) b = (a / (a+b)) * betaIntegral a b := by
  have ha' : 0 < (a+1).re := by simp only [add_re, one_re]; linarith
  have hab : 0 < (a+b).re := by simpa only [add_re] using add_pos ha hb
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hab0 : a+b ≠ 0 := by intro h; simp [h] at hab
  have hG : Gamma (a+b) ≠ 0 := Gamma_ne_zero_of_re_pos hab
  rw [betaIntegral_eq_Gamma_mul_div _ _ ha' hb, betaIntegral_eq_Gamma_mul_div _ _ ha hb,
    Gamma_add_one a ha0, show a+1+b = a+b+1 by ring, Gamma_add_one (a+b) hab0]
  field_simp [hab0, hG] <;> ring

theorem betaIntegral_shift (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    betaIntegral ((a : ℂ) + k) b = (betaMomentRatio a b k : ℂ) * betaIntegral a b := by
  induction k with
  | zero => simp [betaMomentRatio]
  | succ k ih =>
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
    have h1 : 0 < ((a : ℂ) + k).re := by
      simp only [add_re, ratCast_re, natCast_re]
      positivity
    have h2 : 0 < (b : ℂ).re := by simpa only [ratCast_re] using hb'
    rw [Nat.cast_succ, ← add_assoc, betaIntegral_succ_left h1 h2, ih, betaMomentRatio]
    push_cast
    ring

theorem integral_beta_monomial (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (k : ℕ) :
    (∫ t in (0 : ℝ)..1, (t : ℂ)^k * ((t : ℂ)^((a : ℂ)-1) *
      (1-(t : ℂ))^((b : ℂ)-1))) = (betaMomentRatio a b k : ℂ) * betaIntegral a b := by
  rw [← betaIntegral_shift a b ha hb k, betaIntegral]
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.1.ne'
  rw [← mul_assoc, ← cpow_natCast, ← cpow_add _ _ ht0]
  rw [show (k : ℂ) + ((a : ℂ)-1) = (a : ℂ)+k-1 by ring]

theorem betaIntegral_half_half : betaIntegral (1/2) (1/2) = (Real.pi : ℂ) := by
  have hp : (0 : ℝ) < ((1/2 : ℂ)).re := by norm_num
  rw [betaIntegral_eq_Gamma_mul_div _ _ hp hp, show (1/2:ℂ) + 1/2 = 1 by norm_num,
    Gamma_one, div_one]
  have h := Gamma_mul_Gamma_one_sub (1/2 : ℂ)
  rw [show (1 : ℂ) - 1/2 = 1/2 by norm_num,
    show (Real.pi : ℂ) * (1/2) = (Real.pi : ℂ)/2 by ring,
    sin_pi_div_two, div_one] at h
  exact h

/-- Complex representation of a nonnegative beta weight on a compactified leg. -/
noncomputable def betaLegWeight (a b : ℚ) (t : ℝ) : ℂ :=
  (t : ℂ)^((a : ℂ)-1) * (1-(t : ℂ))^((b : ℂ)-1)

theorem betaLegWeight_integrable {a b : ℚ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (betaLegWeight a b) MeasureTheory.volume 0 1 := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  exact betaIntegral_convergent (by simpa only [ratCast_re] using ha')
    (by simpa only [ratCast_re] using hb')

private theorem betaWeight_norm_eq_re (a b : ℚ) {t : ℝ} (ht : t ∈ [[(0 : ℝ), 1]]) :
    ‖betaLegWeight a b t‖ = (betaLegWeight a b t).re := by
  rw [Set.uIcc_of_le (by norm_num)] at ht
  have hp : 0 ≤ 1-t := sub_nonneg.mpr ht.2
  have hL : (t : ℂ)^((a : ℂ)-1) = ((t ^ ((a : ℝ)-1) : ℝ) : ℂ) := by
    rw [ofReal_cpow ht.1]
    push_cast
    rfl
  have hR : (1-(t : ℂ))^((b : ℂ)-1) = (((1-t) ^ ((b : ℝ)-1) : ℝ) : ℂ) := by
    rw [ofReal_cpow hp]
    push_cast
    rfl
  rw [betaLegWeight, hL, hR, ← ofReal_mul, norm_real, ofReal_re, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.rpow_nonneg hp _))]

/-- Exact monomial moments permit one polynomial approximation over the whole leg. -/
theorem betaPolynomial_integral (a b : ℚ) (ha : 0 < a) (hb : 0 < b) (p : ℕ → ℂ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, betaLegWeight a b t *
      (∑ k ∈ Finset.range n, p k * (t : ℂ)^k)) =
      (∑ k ∈ Finset.range n, p k * (betaMomentRatio a b k : ℂ)) * betaIntegral a b := by
  have hterm : (fun t : ℝ ↦ betaLegWeight a b t * (∑ k ∈ Finset.range n, p k * (t : ℂ)^k)) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range n, p k * ((t : ℂ)^k * betaLegWeight a b t) := by
    funext t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [hterm, intervalIntegral.integral_finsetSum, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    simp only [betaLegWeight, integral_beta_monomial a b ha hb k]
    ring
  · intro k _
    have heq : (fun t : ℝ ↦ p k * ((t : ℂ)^k * betaLegWeight a b t)) =
        fun t ↦ betaLegWeight a b t * (p k * (t : ℂ)^k) := by
      funext t
      ring
    rw [heq]
    exact (betaLegWeight_integrable ha hb).mul_continuousOn (by fun_prop)

/-- Integration of the uniform approximation radius against one beta weight. -/
theorem betaLeg_approximation_error {a b : ℚ} (ha : 0 < a) (hb : 0 < b)
    {f p : ℝ → ℂ} {e : ℝ}
    (hf : ContinuousOn f [[(0 : ℝ), 1]]) (hp : ContinuousOn p [[(0 : ℝ), 1]])
    (he : ∀ t ∈ [[(0 : ℝ), 1]], ‖f t-p t‖ ≤ e) :
    ‖(∫ t in (0 : ℝ)..1, betaLegWeight a b t * f t) -
      (∫ t in (0 : ℝ)..1, betaLegWeight a b t * p t)‖ ≤ (betaIntegral a b).re * e := by
  have hw := betaLegWeight_integrable ha hb
  rw [← intervalIntegral.integral_sub (hw.mul_continuousOn hf) (hw.mul_continuousOn hp)]
  have hn : IntervalIntegrable (fun t ↦ ‖betaLegWeight a b t‖) MeasureTheory.volume 0 1 := hw.norm
  have hib : (∫ t in (0 : ℝ)..1, ‖betaLegWeight a b t‖) = (betaIntegral a b).re := by
    calc
      _ = ∫ t in (0 : ℝ)..1, (betaLegWeight a b t).re := by
        apply intervalIntegral.integral_congr
        exact fun _ ht ↦ betaWeight_norm_eq_re a b ht
      _ = _ := intervalIntegral.intervalIntegral_re hw
  have hbound : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioc (0 : ℝ) 1 →
      ‖betaLegWeight a b t * f t - betaLegWeight a b t * p t‖ ≤ ‖betaLegWeight a b t‖ * e := by
    apply Filter.Eventually.of_forall
    intro t ht
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (he t (by
      rw [Set.uIcc_of_le (by norm_num)]
      exact ⟨ht.1.le, ht.2⟩)) (norm_nonneg _)
  exact (intervalIntegral.norm_integral_le_of_norm_le (by norm_num) hbound (hn.mul_const e)).trans_eq
    (by rw [intervalIntegral.integral_mul_const, hib])

end CatalanCore.Uniform.Decay.CurveSign.PeriodEval
