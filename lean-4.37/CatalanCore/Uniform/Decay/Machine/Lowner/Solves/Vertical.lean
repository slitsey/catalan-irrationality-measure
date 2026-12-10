module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Neutral

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux

open Set Filter MeasureTheory
open CatalanCore.Decay.ComplexEnergy

theorem integrable_log_far (μ : Measure ℂ) [IsFiniteMeasure μ] {R d : ℝ}
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hd : 0 < d) {z : ℂ}
    (hfar : ∀ᵐ s ∂μ, d ≤ ‖z-s‖) : Integrable (fun s => Real.log ‖z-s‖) μ := by
  apply Integrable.of_bound (by fun_prop : Measurable (fun s : ℂ => Real.log ‖z-s‖)).aestronglyMeasurable
    (|Real.log d|+|Real.log (max (‖z‖+R) d)|)
  filter_upwards [hμ, hfar] with s hs hf
  have hu : ‖z-s‖ ≤ max (‖z‖+R) d := (norm_sub_le z s).trans ((add_le_add le_rfl hs).trans (le_max_left _ _))
  have hlo := Real.log_le_log hd hf
  have hhi := Real.log_le_log (hd.trans_le hf) hu
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [neg_abs_le (Real.log d), le_abs_self (Real.log (max (‖z‖+R) d)),
    abs_nonneg (Real.log d), abs_nonneg (Real.log (max (‖z‖+R) d))]

theorem horizontal_clearance {R x y : ℝ} {s : ℂ} (hs : ‖s‖ ≤ R) :
    |x|-R ≤ ‖((x : ℂ)+(y : ℂ)*Complex.I)-s‖ := by
  have hsr : |s.re| ≤ R := (Complex.abs_re_le_norm s).trans hs
  have ht : |x| ≤ |x-s.re|+|s.re| := by simpa using abs_add_le (x-s.re) s.re
  have hn := Complex.abs_re_le_norm (((x : ℂ)+(y : ℂ)*Complex.I)-s)
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, zero_mul, sub_zero, add_zero] at hn
  linarith

theorem vertical_potential_lipschitz (μ : Measure ℂ) [IsFiniteMeasure μ] {R x : ℝ}
    (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hx : R < |x|) (a b : ℝ) :
    |potC μ ((x : ℂ)+(a : ℂ)*Complex.I)-potC μ ((x : ℂ)+(b : ℂ)*Complex.I)| ≤
      |a-b|/(|x|-R)*μ.real univ := by
  let z (y : ℝ) : ℂ := (x : ℂ)+(y : ℂ)*Complex.I
  have hd : 0 < |x|-R := sub_pos.mpr hx
  have hfar (y : ℝ) : ∀ᵐ s ∂μ, |x|-R ≤ ‖z y-s‖ := hμ.mono fun s hs => horizontal_clearance hs
  have hia := integrable_log_far μ hμ hd (hfar a)
  have hib := integrable_log_far μ hμ hd (hfar b)
  have hb : ∀ᵐ s ∂μ, ‖Real.log ‖z a-s‖-Real.log ‖z b-s‖‖ ≤ |a-b|/(|x|-R) := by
    filter_upwards [hfar a, hfar b] with s ha hb
    have h := log_norm_lipschitz_lower hd ha hb
    have he : (z a-s)-(z b-s) = ((a-b : ℝ) : ℂ)*Complex.I := by
      dsimp [z]
      push_cast
      ring
    rw [he] at h
    simpa only [Real.norm_eq_abs, norm_mul, Complex.norm_I, mul_one, Complex.norm_real] using h
  have h := norm_integral_le_of_norm_le_const hb
  rw [integral_sub hia hib, Real.norm_eq_abs] at h
  exact h

/-- Exterior vertical strict increase follows from compact support alone.
Mass neutrality is needed for the expansion, but not for this conclusion. -/
theorem neutral_vertical (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {R : ℝ} (hμ : ∀ᵐ s ∂μ, ‖s‖ ≤ R) (hν : ∀ᵐ s ∂ν, ‖s‖ ≤ R) (L : ℝ) :
    ∃ S : ℝ, ∀ x : ℝ, S ≤ |x| → StrictMonoOn (fun y : ℝ => neutralGap μ ν L ⟨x,y⟩) (Ioi 0) := by
  let M := μ.real univ+ν.real univ
  refine ⟨R+2*M+1, ?_⟩
  intro x hx a ha b hb hab
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hxR : R < |x| := by linarith
  have hd : 0 < |x|-R := by linarith
  have hMd : M < |x|-R := by linarith
  have hdiv : M/(|x|-R) < 1 := (div_lt_one hd).mpr hMd
  have hpμ := vertical_potential_lipschitz μ hμ hxR b a
  have hpν := vertical_potential_lipschitz ν hν hxR b a
  rw [abs_of_pos (sub_pos.mpr hab)] at hpμ hpν
  have hsum : (b-a)/(|x|-R)*μ.real univ+(b-a)/(|x|-R)*ν.real univ = (b-a)*(M/(|x|-R)) := by dsimp [M]; ring
  have hm : (b-a)*(M/(|x|-R)) < b-a := by nlinarith
  have hμlo := (abs_le.mp hpμ).2
  have hνlo := (abs_le.mp hpν).1
  have hz (t : ℝ) : ((x : ℂ)+(t : ℂ)*Complex.I) = (⟨x,t⟩ : ℂ) := by apply Complex.ext <;> simp
  simp only [hz] at hμlo hνlo
  change 2*Real.pi*|a|+2*potC ν ⟨x,a⟩-2*potC μ ⟨x,a⟩-2*L <
    2*Real.pi*|b|+2*potC ν ⟨x,b⟩-2*potC μ ⟨x,b⟩-2*L
  rw [abs_of_pos ha, abs_of_pos hb]
  have hpi := Real.two_le_pi
  nlinarith [mul_pos (sub_pos.mpr hab) Real.pi_pos]

end CatalanCore.Uniform.Decay.Machine.Lowner.SolvesAux
